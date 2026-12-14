(** Commuting the raw outer replacement across the original application's
    hidden codomain. The codomain at the variable is the saved codomain
    shifted under its binder. The missing binder substitution is constructed
    and its result recovered by shift cancellation. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticEquality ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticModelCarrier ArithmeticShiftEnvelopes
 ArithmeticShiftTotality ArithmeticShiftOutputScope ArithmeticExistingRawSubstitution ArithmeticRawSubstitutionModelSyntax
 ArithmeticSubstitutionInterchangeConstruction ArithmeticShiftCancellation ArithmeticOriginalModelExistence ArithmeticSourceModelWitnesses
 ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSymbolicClassifierSquare.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs := (nat -> term).
Local Abbreviation rn := rename_term.
Local Abbreviation raw W R op xs := (fact R (Succ W) op xs).
Local Abbreviation mod W R := (model W R (Succ W)).
Local Abbreviation target := ArithmeticRawSubstitutionModelSyntax.target.
Local Abbreviation limit := ArithmeticShiftEnvelopes.limit.
Local Abbreviation result := ArithmeticSubstitutionInterchangeConstruction.result.
Local Abbreviation ext := ArithmeticSourceModelWitnesses.extends.
Definition corner (p:fs) := And (raw (p 0)(p 1) Scope [Succ(Succ(p 6));p 8])
 (And (raw (p 0)(p 1) Scope [Succ(p 6);p 9])
 (And (raw (p 0)(p 1) Scope [p 6;p 10])
 (And (raw (p 0)(p 1) Shift [Succ Zero;p 7;p 8])
 (And (raw (p 0)(p 1) Substitute [Zero;p 9;p 8;p 11])
 (And (raw (p 0)(p 1) Substitute [Zero;p 10;p 11;p 14])
      (raw (p 0)(p 1) Substitute [Zero;p 10;p 9;p 13])))))).
Definition models (p:fs) := And (mod (p 0)(p 1))
 (And (mod (p 2)(p 3))(And (mod (p 4)(p 5))
 (And (Le (limit (p 0))(p 2))(And (Le (p 2)(p 4))(Le (target(p 2))(p 4)))))).
Lemma corner_ren p f : rename_formula f (corner p)=corner (ren f p).
Proof. unfold corner;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma models_ren p f : rename_formula f (models p)=models (ren f p).
Proof. unfold models;cbn [rename_formula];rewrite !model_rename,ArithmeticShiftEnvelopes.limit_rename,
 ArithmeticRawSubstitutionModelSyntax.target_rename;reflexivity. Qed.
Local Ltac get H := first [exact H|exact (and_left _ _ _ H)|let V:=constr:(and_right _ _ _ H) in get V].
Local Ltac lift M V := eapply ArithmeticModelCarrier.original_fact;[exact V|get M|get M|].
Definition raised G p v (M:derives G (models p))(old:derives G (corner p))
 (up:derives G (raw(p 2)(p 3) Shift [Zero;p 10;v])) : derives G (result (p 4) Zero (p 13)(p 7)(p 14)).
Proof.
 pose (low:=transitive G (p 0)(limit(p 0))(p 2)(ArithmeticShiftEnvelopes.carrier_bound G (p 0)) ltac:(get M)).
 pose (both:=transitive G (p 0)(p 2)(p 4) low ltac:(get M)).
 pose (sv:=ArithmeticShiftOutputScope.output_scope G (p 0)(p 1)(p 2)(p 3)(p 6) Zero (p 10) v
   ltac:(get M) ltac:(get M) ltac:(get M) (zero _ _) ltac:(get old) up).
 assert (body:derives G (raw(p 2)(p 3) Scope [Succ(Succ(p 6));p 8])) by (lift M low;get old).
 eapply ex_elim;[eapply (ArithmeticExistingRawSubstitution.construct G (p 2)(p 3)(p 4)(p 5)(Succ(p 6))(Succ Zero) v (p 8));
   [get M|get M|get M|exact sv|exact body|apply ArithmeticSuccessorDeductions.successor_monotone,zero]|].
 match goal with |-derives (?F::?J) _ => pose (mv:=ArithmeticSourceModelWitnesses.under_binder G F);
   pose (W:=F::J);pose (z:=and_right _ _ _ (here J F)) end.
 pose proof (mv _ M) as mm;rewrite models_ren in mm.
 pose proof (mv _ old) as src;rewrite corner_ren in src.
 pose proof (mv _ up) as sh;rewrite fact_rename in sh.
 pose (s:=ren S p).
 assert (cancel:derives W (Eq (Var 0)(s 7))).
 { eapply (ArithmeticShiftCancellation.cross_model W (s 0)(s 1)(s 4)(s 5)(Succ Zero)(shift_term v)(s 7)(s 8)(Var 0));
   [get mm|get mm|get src|exact z]. }
 assert (third:derives W (raw(s 4)(s 5) Substitute [Succ Zero;shift_term v;s 8;s 7])).
 { eapply ArithmeticFactTransport.transport;[|exact z];repeat first [split|apply eq_reflexivity|exact tt|exact cancel]. }
 unfold shift_formula;rewrite ArithmeticSubstitutionInterchangeConstruction.result_rename.
 pose (m0:=and_left _ _ _ mm).
 pose (m1:=and_left _ _ _ (and_right _ _ _ mm)).
 pose (m2:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ mm))).
 pose (transfer:=fun op args=>ArithmeticModelCarrier.original_fact W (s 0)(s 4)(s 1)(s 5) op args (mv _ both) m0 m2).
 eapply (ArithmeticSubstitutionInterchangeConstruction.construct W (s 4)(s 5)(s 6) Zero Zero (s 9)(s 10)(shift_term v)(s 8)(s 11)(s 14)(s 7)(s 13)).
 - get mm. - apply reflexive. - apply zero.
 - apply transfer;get src. - apply transfer;get src. - apply transfer;get src.
 - apply transfer;get src. - apply transfer;get src.
 - eapply (ArithmeticModelCarrier.original_fact W (s 2)(s 4)(s 3)(s 5) Shift);[get mm|exact m1|exact m2|exact sh].
 - exact third. - apply transfer;get src.
Qed.
Theorem commute G p (M:derives G (models p))(old:derives G (corner p)):
 derives G (result (p 4) Zero (p 13)(p 7)(p 14)).
Proof.
 eapply ex_elim;[eapply (ArithmeticShiftTotality.shift_total G (p 0)(p 1)(p 2)(p 3)(p 6) Zero (p 10));
    [get M|get M|get M|apply zero|get old]|].
 match goal with |-derives (?F::?J) _ => pose (mv:=ArithmeticSourceModelWitnesses.under_binder G F);
   pose (W:=F::J);pose (action:=and_right _ _ _ (and_right _ _ _ (here J F))) end.
 unfold shift_formula;rewrite ArithmeticSubstitutionInterchangeConstruction.result_rename.
 eapply (raised W (ren S p)(Var 0));[rewrite <-models_ren;exact (mv _ M)|rewrite <-corner_ren;exact (mv _ old)|exact action].
Qed.
Definition cap W:=Add (limit W) (target(limit W)).
Lemma cap_ren W f:rn f (cap W)=cap (rn f W).
Proof. unfold cap;cbn [rename_term];rewrite ArithmeticRawSubstitutionModelSyntax.target_rename,ArithmeticShiftEnvelopes.limit_rename;reflexivity. Qed.
Definition fill (p:fs) T Y i:=match i with 2=>limit (p 0)|3=>T|4=>cap (p 0)|5=>Y|_=>p i end.
Definition fresh G B F (go:forall K f T,ext G K f->derives K (mod (rn f B) T)->derives K (rename_formula f F)):derives G F.
Proof.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G B (Succ B))|].
 match goal with |-derives (?C::?J) _ => exact (go (C::J) S (Var 0)(ArithmeticSourceModelWitnesses.under_binder G C)(and_right _ _ _ (here J C))) end.
Defined.
Theorem construct G p (M:derives G (mod (p 0)(p 1)))(C:derives G (corner p)):
 derives G (result (cap(p 0)) Zero (p 13)(p 7)(p 14)).
Proof.
 eapply (fresh G (limit(p 0)));intros J f T mv st.
 eapply (fresh J (cap(rn f (p 0))));intros K g Y mg md.
 rewrite !ArithmeticSubstitutionInterchangeConstruction.result_rename,!cap_ren.
 pose (P:=ren g (ren f p)).
 pose proof (mg _ (mv _ C)) as cc;rewrite !corner_ren in cc.
 pose proof (mg _ (mv _ M)) as mm;rewrite !model_rename in mm.
 pose proof (mg _ st) as m1;rewrite model_rename,!ArithmeticShiftEnvelopes.limit_rename in m1;rewrite cap_ren in md.
 eapply (commute K (fill P (rn g T) Y));[|exact cc].
 apply and_intro;[exact mm|apply and_intro;[exact m1|apply and_intro;[exact md|apply and_intro;[apply reflexive|apply and_intro;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]]]]].
Qed.
End ArithmeticFusedSymbolicClassifierSquare.
Print Assumptions ArithmeticFusedSymbolicClassifierSquare.construct.
