(* 这是 PredLogic.v 的参考解答 *)
Require Import List.
Require Import Classical.
Reserved Notation "⟪ x ; .. ; y ⟫" (at level 0).
Fixpoint List_And (ctx : list Prop) : Prop :=
  match ctx with
  | nil => True
  | p :: rest => p /\ List_And rest
  end
  where "⟪ x ; .. ; y ⟫" := (List_And (cons x .. (cons y nil) ..)).

Notation "'[' x ';' .. ';' y ']' |--- z" := 
  (List_And (cons x .. (cons y nil) ..) -> z) (at level 90).

Notation "'[]' |--- z" := 
  (True -> z) (at level 90).

Tactic Notation "setup" := intro ENV.

Ltac extract_nth n env_id name :=
  match eval compute in n with
  | 1 => pose proof (proj1 env_id) as name
  | S ?m => 
      let next_env := fresh "next_env" in
      pose proof (proj2 env_id) as next_env;
      extract_nth m next_env name;
      clear next_env
  end.

Tactic Notation "premise" constr(n) "as" ident(name) := 
  match goal with
  | [ ENV : _ |- _ ] => extract_nth n ENV name
  end.



Tactic Notation "∧i" constr(H1) "," constr(H2) "as" ident(H_new) := 
  pose proof (conj H1 H2) as H_new.
Tactic Notation "∧e_l" constr(H) "as" ident(H_new) := pose proof (proj1 H) as H_new.
Tactic Notation "∧e_r" constr(H) "as" ident(H_new) := pose proof (proj2 H) as H_new.


Tactic Notation "∨i_r" constr(H) "with" constr(LeftProp) "as" ident(H_new) := 
  pose proof (@or_intror LeftProp _ H) as H_new.
Tactic Notation "∨i_l" constr(H) "with" constr(RightProp) "as" ident(H_new) := 
  pose proof (@or_introl _ RightProp H) as H_new.
Tactic Notation "∨e" constr(H_or) "," constr(Box1) "," constr(Box2) "as" ident(H_new) :=
  pose proof (match H_or with
              | or_introl a => Box1 a
              | or_intror b => Box2 b
              end) as H_new.


Lemma Impl_intro_rule : forall (A B : Prop), (A -> B) -> (A -> B).
Proof. exact (fun A B H => H). Qed.
Tactic Notation "→i" ident(H) ":" constr(A) "to" constr(B) "as" ident(Box) := 
  assert (A -> B) as Box; [ intro H | ].


Tactic Notation "→e" constr(H_impl) "," constr(H_prem) "as" ident(H_new) := pose proof (H_impl H_prem) as H_new.
Tactic Notation "mt" constr(H_impl) "," constr(H_neg_b) "as" ident(H_new) :=
  let A := match type of H_impl with ?A -> _ => A end in
  pose proof (fun (ha : A) => H_neg_b (H_impl ha)) as H_new;
  fold (~ A) in H_new.


Tactic Notation "copy" constr(src) "as" ident(dst) := pose proof src as dst.


Tactic Notation "¬¬e" constr(H) "as" ident(H_new) := pose proof (NNPP _ H) as H_new.

Tactic Notation "¬¬i" constr(H) "as" ident(H_new) :=
  let T := type of H in
  pose proof (fun (nH : T -> False) => nH H) as H_new;
  fold (~ T) in H_new;
  fold (~ ~ T) in H_new.

Tactic Notation "pbc" ident(H) ":" constr(A) "as" ident(H_new) := 
 assert (~ ~ A) as H_new; [intro H | fold not; apply NNPP].


(* ================================================================= *)
(* Exercises from "1-prop-logic-handout (1).pdf"                     *)
(* ================================================================= *)

Section Prop_Logic_Constructive.

  Variables P Q R S T : Prop.

  Lemma Ex_p46 : [(P /\ Q) /\ R ; S /\ T] |--- (Q /\ S).
  Proof.
    setup.
    premise 1 as s1.
    premise 2 as s2. 
    ∧e_l s1 as s3.
    ∧e_r s3 as s4.
    ∧e_l s2 as s5.
    ∧i s4, s5 as s6.
    exact s6.
  Qed.

  Lemma Ex_p47 : [ P /\ Q ; R ] |--- Q /\ R.
  Proof.
    setup.
    premise 1 as s1.
    premise 2 as s2.
    
    ∧e_r s1 as s3.
    ∧i s3, s2 as s4.
    
    exact s4.
  Qed.

  Lemma Ex_p49 : [P ; ~ ~ (Q /\ R)] |--- (~ ~ P /\ R).
  Proof.
    setup.
    premise 1 as s1.
    premise 2 as s2.
    ¬¬i s1 as s3.
    ¬¬e s2 as s4.
    ∧e_r s4 as s5.
    ∧i s3, s5 as s6.
    exact s6.
  Qed.

  Lemma Ex_p51 : [P; (P->Q); P -> (Q -> R)] |--- R.
  Proof.
    setup.
    premise 3 as s1.
    premise 2 as s2.
    premise 1 as s3.
    →e s1, s3 as s4.
    →e s2, s3 as s5.
    →e s4, s5 as s6.
    exact s6.
  Qed.

  Lemma Ex_p52 : [P -> (Q -> R); P; ~R] |--- (~ Q).
  Proof.
    setup.
    premise 1 as s1.
    premise 2 as s2.
    premise 3 as s3.
    →e s1, s2 as s4.
    mt s4, s3 as s5.
    exact s5.
  Qed.

  (* Exercise *)
  Lemma Ex_p53 : [ ~ P -> Q ; ~ Q ] |--- P.
  Proof.
    setup.
    premise 1 as s1.
    premise 2 as s2.
    
    mt s1, s2 as s3.
    ¬¬e s3 as s4.
    exact s4.
  Qed.

  (* Exercise *)
  Lemma Ex_p54 : [ P -> ~ Q ; Q ] |--- (~ P).
  Proof.
    setup.
    premise 1 as s1.
    premise 2 as s2.
    
    ¬¬i s2 as s3.
    mt s1, s3 as s5.
    exact s5.
  Qed.

  Lemma Ex_p56 : [~Q -> ~P ] |--- (P -> ~ ~ Q).
  Proof.
    setup.
    premise 1 as s1.
    →i s2 : P to (~ ~ Q) as s5.
    {
      ¬¬i s2 as s3.
      mt s1, s3 as s4.
      exact s4.
    }
    exact s5.
  Qed.

  Lemma Ex_p57 : [] |--- ((Q -> R) -> ((~Q -> ~P) -> (P -> R))).
  Proof.
    setup.
    →i s1 : (Q->R) to ((~Q -> ~P) -> (P -> R)) as b1. {
      →i s2 : ((~Q -> ~P)) to (P -> R) as b2. {
        →i s3 : (P) to (R) as b3. {
          ¬¬i s3 as s4.
          mt s2, s4 as s5.
          ¬¬e s5 as s6.
          →e s1, s6 as s7.
          exact s7.
        }
        exact b3.
      }
      exact b2.
    }
    exact b1.
  Qed.

  Lemma Ex_p58 : [(P /\ Q) -> R] |--- (P -> (Q -> R)).
  Proof.
    setup.
    premise 1 as s1.
    →i s2 : P to (Q -> R) as b1. {
      →i s3 : Q to R as b2. {
        ∧i s2, s3 as s4.
        →e s1, s4 as s5.
        exact s5.
      }
      
      exact b2.
    }
    exact b1.
  Qed. 

  (* Exercise *)
  Lemma Ex_p59 : [ P -> (Q -> R) ] |--- ((P /\ Q) -> R).
  Proof.
    setup.
    premise 1 as s1.
    →i s2 : (P /\ Q) to R as b1. {
      ∧e_l s2 as s3.
      ∧e_r s2 as s4.
      →e s1, s3 as s5.
      →e s5, s4 as s6.
      exact s6.
    }
    exact b1.
  Qed.

  (* Exercise *)
  Lemma Ex_p60 : [ P -> Q ] |--- ((P /\ R) -> (Q /\ R)).
  Proof.
    setup.
    premise 1 as s1.
    →i s2 : (P /\ R) to (Q /\ R) as b1. {
      ∧e_l s2 as s3.
      ∧e_r s2 as s4.
      →e s1, s3 as s5.
      ∧i s5, s4 as s6.
      exact s6.
    }
    exact b1.
  Qed.

  Lemma Ex_p61 : [] |--- (P -> P).
  Proof.
    setup.
    →i s1 : P to P as b1. {
      copy s1 as s2.
      exact s2.
    }
    exact b1.
  Qed.

  Lemma Ex_p63 : [ P \/ Q ] |--- Q \/ P.
  Proof.
    setup.
    premise 1 as s1.
    →i s2 : P to (Q \/ P) as b1. {
      ∨i_r s2 with Q as s3.
      exact s3.
    }
    →i s4 : Q to (Q \/ P) as b2. {
      ∨i_l s4 with P as s5.
      exact s5.
    }
    ∨e s1, b1, b2 as s6.
    exact s6.
  Qed.

  Lemma Ex_p64 : [Q -> R] |--- ((P \/ Q) -> (P \/ R )).
  Proof. 
    setup.
    premise 1 as s1.
    →i s2 : (P \/ Q ) to (P \/ R) as b1. {
      →i s3 :   P to (P \/ R) as b2. {
        ∨i_l s3 with R as s4.
        exact s4.
      }
      →i s5 : Q to (P \/ R) as b3. {
        →e s1, s5 as s6.
        ∨i_r s6 with P as s7. 
        exact s7.
      }
      ∨e s2, b2, b3 as s8.
      exact s8.
    }
    exact b1.
  Qed.

  Lemma Ex_p65 : [(P \/ Q) \/ R] |--- ((P \/ (Q \/ R) )).
  Proof. setup.
    premise 1 as s1.
    →i s2 : (P \/ Q) to (P \/ (Q \/ R)) as b1. {
      →i s3 : (P) to (P \/ (Q \/ R)) as b2. {
        ∨i_l s3 with (Q \/ R) as s4.
        exact s4.
      }
      →i s5 : (Q) to (P \/ (Q \/ R)) as b3. {
        ∨i_l s5 with (R) as s6.
        ∨i_r s6 with (P) as s7.
        exact s7.
      }
      ∨e s2, b2, b3 as s7.
      exact s7.
    }
    →i s9 : R to (P \/ (Q \/ R)) as b4. {
      ∨i_r s9 with Q as s10.
      ∨i_r s10 with P as s11.
      exact s11.
    }
    ∨e s1, b1, b4 as s12.
    exact s12.
  Qed.

  (* Exercise *)
  Lemma Ex_p66 : [ P /\ (Q \/ R) ] |--- ((P /\ Q) \/ (P /\ R)).
  Proof. setup.
    premise 1 as s1.
    ∧e_l s1 as s2. 
    ∧e_r s1 as s3.
    →i s4 : Q to ((P /\ Q) \/ (P /\ R)) as b1. {
      ∧i s2, s4 as s5.
      ∨i_l s5 with (P /\ R) as s6.
      exact s6.
    }
    →i s7 : R to ((P /\ Q) \/ (P /\ R)) as b2. {
      ∧i s2, s7 as s8.
      ∨i_r s8 with (P /\ Q) as s9.
      exact s9.
    }
    ∨e s3, b1, b2 as s10.
    exact s10.
  Qed.

  (* Exercise *)
  Lemma Ex_p67 : [ (P /\ Q) \/ (P /\ R) ] |--- P /\ (Q \/ R).
  Proof. setup.
    premise 1 as s1.
    →i s2 : (P /\ Q) to (P /\ (Q \/ R)) as b1. {
      ∧e_l s2 as s3. 
      ∧e_r s2 as s4.
      ∨i_l s4 with R as s5.
      ∧i s3, s5 as s6.
      exact s6.
    }
    →i s7 : (P /\ R) to (P /\ (Q \/ R)) as b2. {
      ∧e_l s7 as s8.
      ∧e_r s7 as s9. 
      
      ∨i_r s9 with Q as s10.
      ∧i s8, s10 as s11.
      exact s11.
    }
    ∨e s1, b1, b2 as s12.
    exact s12.
  Qed.

End Prop_Logic_Constructive.


Tactic Notation "¬e" constr(H_phi) "," constr(H_not_phi) "as" ident(H_bot) := pose proof (H_not_phi H_phi) as H_bot.
Tactic Notation "⊥e" constr(H_bot) "with" constr(Phi) "as" ident(H_new) := 
  pose proof (False_ind Phi H_bot) as H_new.
Tactic Notation "¬i" ident(H) ":" constr(Box_ref) "as" ident(Result_name) := 
  assert (H : ~Box_ref); [ intro H | fold not].
Section Prop_Logic_Classical.

Variable p q r : Prop.

Lemma Ex_p69 : [ ~p \/ q ] |--- (p -> q).
Proof.
  setup.
  premise 1 as s1.
  →i s2 : (~p) to (p -> q) as b1. {
    →i s3 : p to q as b3_to_5. {
      ¬e s3, s2 as s4.
      ⊥e s4 with q as s5.
      exact s5.
    }
    exact b3_to_5.
  }
  →i s7 : q to (p -> q) as b2. {
    →i s8 : p to q as b8_to_9. {
      copy s7 as s9.
      exact s9.
    }
    exact b8_to_9.
  }
  ∨e s1, b1, b2 as s11.
  exact s11.
Qed.

Lemma Ex_p71 : [ p -> q ; p -> ~q ] |--- (~p).
Proof.
  setup.
  (* 1. p -> q   premise *)
  premise 1 as s1.
  (* 2. p -> ~q  premise *)
  premise 2 as s2.
  ¬i s3 : p as b1. {
    
    (* 4. q   →-elim 1, 3 *)
    →e s1, s3 as s4.
    
    (* 5. ~q  →-elim 2, 3 *)
    →e s2, s3 as s5.
    
    (* 6. ⊥   ¬-elim 4, 5 *)
    ¬e s4, s5 as s6.
    exact s6.
  }
  (* 7. ~p   ¬-intro 3-6 *)
  exact s3.
Qed.

Lemma Ex_p72 : [ (p /\ (~q)) -> r ; ~r ; p ] |--- (q).
Proof. setup.
  premise 1 as s1.
  premise 2 as s2.
  premise 3 as s3.
  ¬i s4 : (~q) as b1. {
    ∧i s3, s4 as s5.
    →e s1, s5 as s6.
    ¬e s6, s2 as s7.
    exact s7.
  }
  ¬¬e s4 as s9.
  exact s9.
Qed.

Lemma Ex_p73 : [ p -> ~ p ] |--- (~ p).
Proof. setup.
    premise 1 as s1. (* p -> ~p *)
    ¬i s2 : p as b1. {
      →e s1, s2 as s3.
      ¬e s2, s3 as s4.
      exact s4.
    }
    exact s2.
  Qed.

Lemma Ex_p74 : [p -> (q -> r) ; p ; ~ r] |--- (~ q).
Proof. setup.
    premise 1 as s1. (* p -> (q -> r) *)
    premise 2 as s2. (* p *)
    premise 3 as s3. (* ~r *)
    ¬i s4 : q as b1. {
      →e s1, s2 as s5.
      →e s5, s4 as s6.
      ¬e s6, s3 as s7.
      exact s7.
    }
    exact s4.
  Qed.
End Prop_Logic_Classical. 


Tactic Notation "∀e" constr(H_forall) "with" constr(t) "as" ident(H_new) :=
  pose proof (H_forall t) as H_new.
  
Tactic Notation "∀i" "fresh" ident(x0) "for" constr(Box_ref) "as" ident(Result_name) :=
  assert (Result_name : Box_ref); [ intro x0 | ].

Ltac exists_intro s t x H_name :=
  let H_tmp := fresh "H_tmp" in
  pose proof s as H_tmp;
  pattern t in H_tmp;
  match type of H_tmp with
  | ?P t =>
      assert (H_name : exists x, P x) by (exists t; exact H_tmp);
      cbv beta in H_name; 
      clear H_tmp
  end.

Tactic Notation "∃i" constr(stmt) "with" constr(abst) "to" ident(nname) "as" ident(Hnew):= exists_intro stmt abst nname Hnew.

Tactic Notation "∃e" constr(H) "as" ident(x0) "," ident(H_new) :=
  destruct H as [x0 H_new].

Section FOL_Proof.
  Variable U : Type.
  Variables P Q : U -> Prop.

  Lemma Ex_p45 : [ (forall x, P x -> Q x) ; (forall x, P x) ] |--- (forall x, Q x).
  Proof.
    setup.
    premise 1 as s1.
    premise 2 as s2.
    ∀i fresh x0 for (forall x, Q x) as b1. {
      ∀e s1 with x0 as s4.
      ∀e s2 with x0 as s5.
      →e s4, s5 as s6.
      exact s6.
    }
    exact b1.
  Qed.
  
  Variable t : U.
  Lemma Ex_pp46 : [ P t ; forall x, P x -> ~ Q x ] |--- (~ Q t).
  Proof. setup.
    premise 1 as s1.
    premise 2 as s2.
    ∀e s2 with t as s3.
    →e s3, s1 as s4.
    exact s4.
  Qed.

Lemma Ex_pp50 : [forall x, P x ] |--- (exists x, P(x)).
Proof. setup.
  premise 1 as s1.
  ∀e s1 with t as s2.
  ∃i s2 with t to x as s3.
  exact s3.
Qed.

Lemma Ex_pp51 : [ forall x, P x -> Q x ; exists x, P x ] |--- (exists x, Q x).
  Proof.
    setup.
    premise 1 as s1.
    premise 2 as s2.
    ∃e s2 as x0, s3.
    ∀e s1 with x0 as s4. 
    →e s4, s3 as s5.
    ∃i s5 with x0 to t as s6.
    exact s6.
Qed.

Lemma Ex_pp54 : [ exists x, P x ; forall x y, P x -> Q y ] |--- (forall y, Q y).
  Proof.
    setup.
    premise 1 as s1.
    premise 2 as s2.
    ∀i fresh y0 for (forall y, Q y) as b1. {
      ∃e s1 as x0, s8.
      ∀e s2 with x0 as s3.
      ∀e s3 with y0 as s3.
      →e s3, s8 as s5. 
      exact s5.
    }
    exact b1.
  Qed.

  Lemma Ex_pp57 : [ ~ (forall x, P x) ] |--- (exists x, ~ P x).
  Proof.
    setup.
    premise 1 as s1.
    pbc Hcons : (exists x, ~(P x)) as s2. {
      ∀i fresh x0 for (forall x, P x) as s3. {
        pbc Hnil : (P x0) as s4. {
          ∃i Hnil with x0 to x as s5.
          ¬e s5, Hcons as s6.
          exact s6.
        }
        exact s4.
      }
      ¬e s3, s1 as s7.
      exact s7.
    }
    exact s2.
  Qed.

  Lemma Ex_pp58 : [ exists x, ~ P x ] |--- (~ forall x, P x).
  Proof.
    setup.
    premise 1 as s1.
    ¬i H : (forall x, P x) as H1. {
      ∃e s1 as x0, s4.
      ∀e H with x0 as H.
      ¬e H, s4 as s5.
      exact s5.
    }
    exact H.
  Qed.

  Lemma Ex_pp59 : [ exists x, P x \/ Q x ] |--- (exists x, P x) \/ (exists x, Q x).
  Proof.
    setup.
    (* 1. ∃x (P(x) ∨ Q(x))          premise *)
    premise 1 as s1.
    (* 2-4. x0 (fresh), P(x0) ∨ Q(x0) assumption (开启 ∃x-elim 外层框) *)
    (* 目标是得出结论 (∃x P(x)) ∨ (∃x Q(x)) *)
    ∃e s1 as x0, b1. {
      (* 5. P(x0)                     assumption (开启 ∨-elim 左分支框) *)
      →i h_P : (P x0) to ((exists x, P x) \/ (exists x, Q x)) as b_left. {
        (* 6. ∃x P(x)                   ∃x-intro 5 *)
        ∃i  h_P with x0 to x as s6.
        (* 7. (∃x P(x)) ∨ (∃x Q(x))     ∨-intro_l 6 *)
        ∨i_l s6 with ((exists x, Q x)) as s7.
        exact s7. 
      }
      (* 8. Q(x0)                     assumption (开启 ∨-elim 右分支框) *)
      →i h_Q : (Q x0) to ((exists x, P x) \/ (exists x, Q x)) as b_right. {
        (* 9. ∃x Q(x)                   ∃x-intro 8 *)
        ∃i h_Q with x0 to t as s9.
        (* 10. (∃x P(x)) ∨ (∃x Q(x))    ∨-intro_r 9 *)
        ∨i_r s9 with ((exists x, P x)) as s10.
        exact s10. 
      }
      (* 11. (∃x P(x)) ∨ (∃x Q(x))      ∨-elim 4, 5-7, 8-10 *)
      ∨e b1, b_left, b_right as s11.
      exact s11. 
    }
    (* 12. (∃x P(x)) ∨ (∃x Q(x))        ∃x-elim 1, 2-11 *)
  Qed.

  Lemma Ex_pp60a_proof : [ (exists x, P x) \/ (exists x, Q x) ] |--- (exists x, P x \/ Q x).
  Proof.
    setup.
    
    (* 1. (∃x P(x)) ∨ (∃x Q(x))        premise *)
    premise 1 as s1.

    (* 开启 ∨-elim 左分支框：假设 ∃x P(x) 成立 *)
    →i h_left : (exists x, P x) to (exists x, P x \/ Q x) as b_left. {
      
      (* 开启 ∃-elim 内层框：引入 x0, 假设 P(x0) *)
      ∃e h_left as x0, h_P. {
        ∨i_l h_P with (Q x0) as s_or1. 
        ∃i s_or1 with x0 to x as sres.
        exact sres.
      }
    }

    (* 开启 ∨-elim 右分支框：假设 ∃x Q(x) 成立 *)
    →i h_right : (exists x, Q x) to (exists x, P x \/ Q x) as b_right. {
      
      (* 开启 ∃-elim 内层框：引入 x0, 假设 Q(x0) *)
      ∃e h_right as x0, b_ex2. {
        ∨i_r b_ex2 with (P x0) as s_or2.  
        
        (* ∃-intro 得出 ∃x(P(x) ∨ Q(x)) *)
        ∃i s_or2 with x0 to x as s_res2.
        exact s_res2. 
      }
    }

    ∨e s1, b_left, b_right as s_final.

    exact s_final.
  Qed.

   Variable P1 : U -> U -> Prop.

  Lemma Ex_pp60b_proof : [ exists x, exists y, P1 x y ] |--- (exists y, exists x, P1 x y).
  Proof.
    setup.
    premise 1 as s1.
    ∃e s1 as x0, s_outer. {
      ∃e s_outer as y0, h_P. {
        ∃i h_P with x0 to x as s_exX.
        ∃i s_exX with y0 to y as s_exY.
        exact s_exY. 
      }
    }
  Qed.
End FOL_Proof.

Section Proof_Syllogism.
  Variable U : Type.
  Variables A K J : U -> Prop.

 

  Lemma Complex_Syllogism : 
    [ forall x, A x \/ K x ; 
      forall x, J x -> ~ A x ; 
      exists x, ~ K x ] 
    |--- (exists x, ~ J x).
  Proof.
    setup.
    
    (* 1. ∀x(A(x) ∨ K(x))           premise *)
    premise 1 as s1.
    (* 2. ∀x(J(x) → ¬A(x))          premise *)
    premise 2 as s2.
    (* 3. ∃x ¬K(x)                  premise *)
    premise 3 as s3.
    ∃e s3 as x0, b_ex. {
      (* 4. 实例化前提1得到: A(x0) ∨ K(x0) *)
      ∀e s1 with x0 as s_or.
      →i h_A : (A x0) to (exists x, ~ J x) as b_left. {
        ¬i h_J : (J x0) as b_notJ. {
          (* 实例化前提2得到: J(x0) → ¬A(x0) *)
          ∀e s2 with x0 as s_impl.
          (* ¬A(x0) (本质上是 A(x0) -> False) *)
          →e s_impl, h_J as s_nA.
          (* 结合左分支的假设 A(x0)，得出 False *)
          →e s_nA, h_A as s_bot1.
          exact s_bot1. (* 闭合 ¬-intro 框 *)
        }
        
        (* 此时 b_notJ 类型为 ~J(x0)，使用 ∃-intro 包裹起来 *)
        ∃i h_J with x0 to x as s_res_left.
        exact s_res_left. (* 闭合左分支框 *)
      }
      (* 开启 ∨-elim 右分支框：假设 K(x0) 成立 *)
      →i h_K : (K x0) to (exists x, ~ J x) as b_right. {

        ¬e h_K, b_ex as Hbot.
        ⊥e Hbot with (exists x : U, ~J x) as Hres.
        exact Hres.
      }

      (* 5. 综合 s_or (A(x0) ∨ K(x0)) 以及左右两个分支框 *)
      ∨e s_or, b_left, b_right as s_box_res.
      exact s_box_res. (* 闭合 ∃-elim 外层框 *)
    }
  Qed.
End Proof_Syllogism.


Lemma Ex_p64_coq : forall P Q R : Prop, (Q -> R) -> ((P \/ Q) -> (P \/ R)).
Proof.
  intros. 
  destruct H0 as [H1 | H2].
  + left. auto.
  + pose proof (H). pose proof (H H2) as H3. right. auto.
Qed.

Theorem and_assoc1: forall P Q R: Prop,
  P /\ (Q /\ R) -> (P /\ Q) /\ R.
Proof.
  intros. 
  destruct H as [Hp [Hq Hr]].
  split. 
  + split. auto. auto.
  + auto.
Qed.

Lemma exist0 : forall P Q : Prop -> Prop, 
  (forall x : Prop, P x) -> (exists x : Prop, P x).
Proof.
  intros P Q H.
  exists False. 
  apply H.
Qed.

Lemma noteg : forall P Q : Prop, P -> ~P -> 2+2=5.
Proof.
  intros.
  unfold not in H0.
  pose proof H0 H.
  exfalso.
  auto.
Qed.
