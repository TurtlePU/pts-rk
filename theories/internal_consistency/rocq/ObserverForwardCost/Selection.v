(** The observation and the price of the selected operand refer to the same
    concrete witness, also for repeated domain entries with different prices. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Import Construct.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticFactTransport.
From PTSrk.FiniteObservations Require Import ObservationCases ArgumentSelection.
From ObserverSubstitution Require Import VariableWitness ShiftResources.
From ObserverForwardCost Require Import CostLinks Bank Slices.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Definition pack (e:env):=Config (Tables (e 4) (e 5) (e 6) (e 7) (e 8) (e 9) (e 10)) (Prices (e 0) (e 1) (e 11)).
Definition authority (P:config):=And (models P) (CostProgram.model (carrier (rates P)) (table (rates P))).
Lemma auth_sub P f:subst_formula f (authority P)=authority (mapped (subst_term f) P).
Proof. unfold authority,models,ObservationProgram.model;cbn [subst_formula];rewrite ArithmeticHornModelSubstitution.original_model_subst,!ArithmeticLeastModelSubstitution.least_subst,!ArithmeticHornModelSubstitution.relative_operator_subst,Payment.model_sub;reflexivity. Qed.
Definition point (P:config) a E u q xs ds j:=Imp (old P Maximum [xs;q]) (Imp (old P Children [a;E;u;xs;ds])
 (Imp (Le j (factor (rates P))) (supplied P a E u q))).
Lemma point_sub P a E u q xs ds j f:subst_formula f (point P a E u q xs ds j)=point (mapped (subst_term f) P)
 (subst_term f a) (subst_term f E) (subst_term f u) (subst_term f q) (subst_term f xs) (subst_term f ds) (subst_term f j).
Proof. unfold point,old;cbn [subst_formula];rewrite !fact_subst,supplied_sub;reflexivity. Qed.
Definition target (b:bool):=if b then Eq Zero Zero else point (pack (fun i=>Var (4+i))) (Var 16) (Var 17) (Var 18) (Var 19) (Var 0) (Var 1) (Var 3).
Lemma shape e xs ds p j:result target false e [xs;ds;p;j]=point (pack e) (e 12) (e 13) (e 14) (e 15) xs ds j.
Proof. unfold result,target;rewrite point_sub;reflexivity. Qed.
Lemma small b:bounded (target b).
Proof. destruct b;[constructor|apply bounded_imp;[apply fact_bounded|apply bounded_imp;[apply fact_bounded|apply bounded_imp;[constructor|apply bounded_ex,bounded_and;[apply bounded_link|apply fact_bounded]]]]]. Qed.
Lemma head_token G P a E u h q (H:derives G (Eq h q)) (R:derives G (supplied P a E u h)):derives G (supplied P a E u q).
Proof. pose proof(eq_subst G h q (supplied (mapped shift_term P) (shift_term a) (shift_term E) (shift_term u) (Var 0))) as v;unfold inst in v;rewrite !supplied_sub,!Bank.map_sh,!instantiate_shift_term in v;exact(v H R). Qed.
Lemma both_prices G k h j (l:derives G (Le (Add h j) k)):derives G (And (Le h k) (Le j k)).
Proof. apply and_intro;eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact l|eapply right_equality;[apply ArithmeticAdditionOrder.commutative|apply ArithmeticAdditionCancellation.extend_right]|exact l]. Qed.
Lemma cases_ok:RowInduction.cases false false (authority (pack Var)) target.
Proof.
 intros t i inc;destruct t,i;cbn [group In] in inc;try solve [exfalso;intuition discriminate];intros G e M C W I;
 try solve [apply eq_reflexivity];rewrite auth_sub in M;
 change (derives G (authority (pack e))) in M;pose (md:=and_left _ _ _ M);pose (cost:=and_right _ _ _ M);
 cbn [head_at CostProgram.output wt snd];rewrite shape;apply imp_intro,imp_intro,imp_intro;
 match goal with |-derives (?cap::?bank::?lookup::?ctx) _=>pose (cap0:=here (bank::lookup::ctx) cap);pose (bank0:=under _ cap _ (here (lookup::ctx) bank));pose (mem:=under _ cap _ (under _ bank _ (here ctx lookup)));
 pose (md0:=under _ cap _ (under _ bank _ (under _ lookup _ md)));pose (cost0:=under _ cap _ (under _ bank _ (under _ lookup _ cost))) end.
 - apply false_elim;eapply ObservationCases.empty_absurd;[|exact mem];component md0.
 - pose (hd:=C 0 _ _ eq_refl). pose (tl:=C 1 _ _ eq_refl).
   pose proof (here_prior G false false target e _ false [Var 1;Var 3;Var 5;Var 7] I eq_refl ltac:(apply ArithmeticPairDeductions.right_bound) tl) as rec0;rewrite shape in rec0.
   pose (rows:=split_bank _ _ _ _ _ _ _ _ _ _ _ _ ltac:(component md0) bank0).
   pose (part:=both_prices _ _ _ _ cap0).
   eapply or_elim;[eapply ObservationCases.membership;[|exact mem];component md0| |].
   + eapply head_token;[apply here|]. eapply (Bank.offer _ _ _ _ _ _ (Var 2)).
     * apply under;eapply transitive;[exact (old_field _ (pack e) _ _ 4 (and_left _ _ _ rows))|component md0].
     * apply (Slices.head_link _ _ _ _ (Var 4) (Var 6));[apply under;exact cost0|apply under;exact (and_left _ _ _ part)|do 4 apply under;exact hd].
     * apply ShiftResources.copy;[apply under;exact md0|apply under;exact (and_left _ _ _ rows)].
   + eapply imp_elim;[eapply imp_elim;[eapply imp_elim;[do 4 apply under;exact rec0|apply here]|apply under;exact (and_right _ _ _ rows)]|apply under;exact (and_right _ _ _ part)].
Qed.
Definition params (P:config) a E u q i:=nth i [carrier (rates P);table (rates P);Zero;Zero;raw_bound P;raw_table P;old_bound P;old_table P;new_bound P;new_table P;pool P;factor (rates P);a;E;u;q] Zero.
Theorem select G P a E u q xs ds p j (M:derives G (authority P)) (B:derives G (old P Children [a;E;u;xs;ds]))
 (W:derives G (weight (rates P) false xs ds p j)) (L:derives G (old P Maximum [xs;q])) (cap:derives G (Le j (factor (rates P)))):
 derives G (supplied P a E u q).
Proof.
 pose (e:=params P a E u q). pose proof (RowInduction.run false false (authority (pack Var)) target small cases_ok G e false [xs;ds;p;j] eq_refl (and_right _ _ _ M) ltac:(rewrite auth_sub;exact M) W) as s;
 rewrite shape in s;exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ s L) B) cap).
Qed.
Theorem initial G P a E u xs ds p j (M:derives G (authority P)) (B:derives G (old P Children [a;E;u;xs;ds]))
 (W:derives G (weight (rates P) false xs ds p j)) (cap:derives G (Le j (factor (rates P)))):
 derives G (selected P Zero a (binary GExtend E xs) E u).
Proof.
 apply establish;intros J f q mv L;rewrite ArithmeticBinaryConstructors.binary_rename in L.
 pose proof (mv _ (and_left _ _ _ M)) as md;rewrite models_ren in md.
 pose proof (mv _ (and_right _ _ _ M)) as mc;rewrite CostProgram.model_ren in mc.
 eapply select;[apply and_intro;[exact md|exact mc]| | |eapply ObservationCases.newest;[|exact L];component md|exact (mv _ cap)].
 - pose proof (mv _ B) as b;unfold old in b;rewrite fact_rename in b;exact b.
 - pose proof (mv _ W) as w;rewrite weight_ren in w;exact w.
Qed.
Print Assumptions select.
Print Assumptions initial.
