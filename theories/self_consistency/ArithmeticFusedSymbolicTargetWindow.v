(** The target context may grow under every retained binder. Measure it
    against the actual source context in the same bounded model. One
    elementary envelope then covers all of its successive extensions. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticFusedSymbolicSite ArithmeticFusedSymbolicSiteStep
 ArithmeticFusedSymbolicSiteBounds ArithmeticTreeCodes ArithmeticPairEnvelope ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticCallBounds
 ArithmeticShiftEnvelopes ArithmeticContextInsertionBounds ArithmeticTermTowerBounds ArithmeticFusedZeroBinderPrice ArithmeticExponentLaws
 ArithmeticDiscreteOrder ArithmeticClauseFormula ArithmeticTypedEnvironmentSyntax ArithmeticFusedSymbolicRecursiveTyping ArithmeticBinaryConstructors.
Module ArithmeticFusedSymbolicTargetWindow.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation state:=ArithmeticFusedSymbolicSite.state. Local Abbreviation link:=ArithmeticFusedSymbolicSiteStep.link. Local Abbreviation xt:=(binary GExtend).
Local Abbreviation rn:=rename_term. Local Abbreviation lam:=(binary TLam).
Definition window B C D:=ArithmeticPairEnvelope.envelope (ArithmeticContextInsertionBounds.exponent B C) D.
Definition limit B:=Exp (ArithmeticContextInsertionBounds.exponent B B).
Definition radius B:=iterate 128 B.
Lemma window_ren B C D g:rename_formula g (window B C D)=window (rn g B)(rn g C)(rn g D).
Proof. unfold window,ArithmeticPairEnvelope.envelope;cbn [rename_formula rename_term];rewrite ArithmeticContextInsertionBounds.exponent_rename;reflexivity. Qed.
Lemma window_sub B C D g:subst_formula g (window B C D)=window (subst_term g B)(subst_term g C)(subst_term g D).
Proof. unfold window,ArithmeticPairEnvelope.envelope;cbn [subst_formula subst_term];rewrite ArithmeticContextInsertionBounds.exponent_subst;reflexivity. Qed.
Local Lemma lim_sub B g:subst_term g (limit B)=limit (subst_term g B).
Proof. unfold limit;cbn [subst_term];rewrite ArithmeticContextInsertionBounds.exponent_subst;reflexivity. Qed.
Definition paid G B:derives G (Le (limit B)(radius B)).
Proof. pose (k:=height (limit (Var 0)));eapply transitive;[apply (ArithmeticFusedZeroBinderPrice.one limit k lim_sub eq_refl G B B (reflexive _ _))|
 apply (height_monotone k 128);unfold k;vm_compute;repeat constructor]. Qed.
Definition initial G B C D (d:derives G (Le D B)):derives G (window B C D).
Proof. apply ArithmeticShiftEnvelopes.input_envelope;eapply transitive;[exact d|eapply transitive;[apply successor_right,reflexive|apply ArithmeticAdditionCancellation.extend_right]]. Defined.
Definition bound G B C D (w:derives G (window B C D))(c:derives G (Le C B)):derives G (Le D (radius B)).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|]. eapply transitive;[exact w|]. eapply transitive;[|apply paid].
 apply ArithmeticExponentLaws.monotone,ArithmeticShiftEnvelopes.monotone;[apply reflexive|exact c]. Defined.
Definition fields G Q p q (s:nat->term)(site:derives G (state Q p q s)):
 derives G (And (Le (s 0)(normal_bound Q))(And (Le (s 1)(normal_bound Q))(And (Le (s 8)(normal_bound Q))(Le (s 11)(normal_bound Q))))).
Proof.
 pose (st:=and_right _ _ _ site). pose (op:=and_right _ _ _ (and_right _ _ _ st)).
 pose (ty:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ st))).
 pose (td:=and_right _ _ _ (and_left _ _ _ (and_left _ _ _ op))). pose (cd:=and_right _ _ _ (and_left _ _ _ (and_right _ _ _ op))).
 pose (t:=fun i=>ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [s 0;s 6;s 7;s 8] i td)).
 pose (z:=fun i=>ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [s 0;s 9;s 10;s 11] i cd)).
 apply and_intro;[exact (t 0)|apply and_intro;[exact (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing)
 [Succ(s 0);s 1;s 4;s 5] 1 ty))|apply and_intro;[exact (t 3)|exact (z 3)]]].
Defined.
Definition context_eq G B C C' D (e:derives G (Eq C C'))(h:derives G (window B C D)):derives G (window B C' D).
Proof. pose proof (eq_subst G C C' (window (shift_term B)(Var 0)(shift_term D))) as p;unfold inst in p;
 rewrite !window_sub,!ArithmeticEquality.instantiate_shift_term in p;exact (p e h). Defined.
Definition extend G Q p q (s v:nat->term) a D (site:derives G (state Q p q s))(edge:derives G (link Q s v a))
 (w:derives G (window (normal_bound Q)(s 1)D)):derives G (window (normal_bound Q)(v 1)(xt D(v 17))).
Proof.
 assert (ctx:derives G (Eq (v 1)(xt(s 1)a))) by (eapply and_left;do 5 eapply and_right;exact edge).
 assert (head:derives G (Eq (s 8)(lam(v 17)(v 8)))) by (eapply and_left;do 2 eapply and_right;exact edge).
 pose (bs:=fields _ _ _ _ _ site).
 assert (cap:derives G (Le (v 17)(normal_bound Q))).
 { eapply transitive;[apply ArithmeticCallBounds.forget_successor;apply ArithmeticBinaryConstructors.first_bound|].
   eapply left_equality;[exact head|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ bs)))]. }
 eapply context_eq;[apply symmetry;exact ctx|].
 eapply (ArithmeticContextInsertionBounds.lifted G (normal_bound Q)(normal_bound Q)(s 1)a D(v 17));[apply reflexive|exact w|].
 apply ArithmeticShiftEnvelopes.input_envelope;eapply transitive;[exact cap|apply ArithmeticAdditionCancellation.extend_right].
Qed.
End ArithmeticFusedSymbolicTargetWindow.
Print Assumptions ArithmeticFusedSymbolicTargetWindow.extend.
Print Assumptions ArithmeticFusedSymbolicTargetWindow.paid.
