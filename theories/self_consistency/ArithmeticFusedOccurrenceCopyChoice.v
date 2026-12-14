(** Exhaust the possible lambda roots of a physical decorated substitution.
    A retained lambda comes from the body. In the selected-variable branch
    both the whole resulting term and the whole resulting stamp are the
    genuine argument, and the original name decodes at the requested cutoff. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticCallSyntax ArithmeticFactTransport ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticFusedOccurrenceCopyHead ArithmeticTypedEnvironmentSyntax ArithmeticFusedZeroApplication ArithmeticRankedSelectionOrigin ArithmeticStampCopyViews
 ArithmeticOccurrenceRouteAlternatives ArithmeticOccurrenceCopyDescent ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyChoice.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation var:=(unary TVar). Local Abbreviation lam:=(binary TLam).
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation move:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda.
Definition name (p:fs) k t c:=And (Eq t(var c))(ArithmeticCheckerFacts.fact (p 1)(Succ(p 0)) Natural [c;k]).
Definition language:ArithmeticOccurrenceRouteAlternatives.language.
Proof.
 refine (ArithmeticOccurrenceRouteAlternatives.Cases (fun _=>1)(fun _ p k t _ _ _ (s:fs)=>name p k t (s 0)) _ _ _ _).
 - intros bit p q k t n u a s r E H;unfold name;rewrite (E 0),(E 1),(H 0) by lia;reflexivity.
 - intros;unfold name;cbn [rename_formula];rewrite ArithmeticArgumentPruning.unary_rename,ArithmeticCheckerFacts.fact_rename;reflexivity.
 - intros;unfold name,var,unary;cbn [subst_formula];rewrite ArithmeticCallSyntax.pair_subst,ArithmeticCheckerFacts.fact_subst;reflexivity.
 - intros;apply bounded_and;[apply bounded_eq|apply ArithmeticCheckerFacts.fact_bounded].
Defined.
Definition picked p k t:=ArithmeticOccurrenceRouteAlternatives.branch language true p k t Zero Zero Zero.
Lemma picked_ren p k t f:rename_formula f(picked p k t)=picked(ren f p)(rn f k)(rn f t).
Proof. unfold picked;rewrite ArithmeticOccurrenceRouteAlternatives.branch_ren;reflexivity. Qed.
Definition select G p k t c (T:derives G(Eq t(var c)))(N:derives G(ArithmeticCheckerFacts.fact(p 1)(Succ(p 0))Natural[c;k])):
 derives G(picked p k t).
Proof.
 assert (B:derives G(Le c(p 0))) by (apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ _ _ 0 N)).
 pose (d:=ArithmeticOccurrenceRouteAlternatives.pack language G true p k t Zero Zero Zero (fun _=>c)(fun _ _=>B)(and_intro _ _ _ T N)).
 eapply or_elim;[exact d|apply here|apply here].
Qed.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation kind:=ArithmeticFusedOccurrenceCopyHead.kind.
Definition alternatives bit p k x e t u a:=Or (shape bit t)(And(picked p k t)(And(shape bit x)(And(Eq u x)(Eq a e)))).
Lemma alternatives_ren bit p k x e t u a f:rename_formula f(alternatives bit p k x e t u a)=alternatives bit (ren f p)(rn f k)(rn f x)(rn f e)(rn f t)(rn f u)(rn f a).
Proof. unfold alternatives;cbn [rename_formula];rewrite !ArithmeticFusedOccurrenceCopyHead.shape_ren,picked_ren;reflexivity. Qed.
Definition at_binary G bit p k x e t b u a A z (M:derives G(cm p))(C:derives G(move p k x e t b u a))(E:derives G(Eq u(binary(kind bit)A z))):
 derives G(alternatives bit p k x e t u a).
Proof.
 assert (R:derives G(ArithmeticCheckerFacts.fact (p 1)(Succ(p 0)) Substitute [k;x;t;binary(kind bit)A z])).
 { eapply ArithmeticFactTransport.transport;[|eapply and_left;exact C];repeat first[split|exact tt|apply eq_reflexivity|exact E]. }
 eapply (ArithmeticFusedOccurrenceCopyHead.raw G bit (p 0)(p 1)k x t A z _ (and_left _ _ _ M)R).
 - intros K f c mv T N L;rewrite alternatives_ren;apply or_right.
   pose proof (mv _ M) as mm;rewrite ArithmeticOccurrenceCopyDescent.models_ren in mm.
   pose proof (mv _ C) as cp;rewrite ArithmeticOccurrenceCopyDescent.move_ren in cp.
   pose proof (mv _ E) as ee;cbn [rename_formula] in ee;rewrite ArithmeticBinaryConstructors.binary_rename in ee.
   pose (q:=ren f p).
   assert (V:derives K(ArithmeticOccurrenceCopyDescent.sublabel q (rn f k)(rn f e)(var c)(rn f b)(rn f a))).
   { eapply ArithmeticFactTransport.transport;[|eapply and_right;exact cp];repeat first[split|exact tt|apply eq_reflexivity|exact T]. }
   pose (st:=ArithmeticStampCopyViews.selected_variable K (q 2)(q 3)(q 0)(q 1)(q 0)(q 1)(rn f e)(rn f k)c(rn f b)(rn f a)
   (and_left _ _ _ mm)(and_left _ _ _ mm)(and_right _ _ _ mm)V N).
   apply and_intro;[eapply select;[exact T|exact N]|apply and_intro;[eapply ArithmeticFusedOccurrenceCopyHead.shape_at;exact L|apply and_intro;[eapply transitivity;[exact ee|apply symmetry;exact L]|apply symmetry;exact st]]].
 - intros K f mv data;rewrite alternatives_ren;apply or_left;exact data.
Qed.
Theorem both_shapes G bit p k x e t b u a (M:derives G(cm p))(C:derives G(move p k x e t b u a))(L:derives G(shape bit u)):
 derives G(alternatives bit p k x e t u a).
Proof.
 unfold shape in L;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact L];unfold ArithmeticQuantifierBlocks.raise;rewrite alternatives_ren.
 pose (mv:=ArithmeticSourceModelWitnesses.under_block 2 G u (ArithmeticFusedOccurrenceCopyHead.point bit (ArithmeticClauseFormula.up 2 u)(Var 1)(Var 0))).
 pose proof (mv _ M) as mm;rewrite ArithmeticOccurrenceCopyDescent.models_ren in mm.
 pose proof (mv _ C) as cc;rewrite ArithmeticOccurrenceCopyDescent.move_ren in cc.
 eapply at_binary;[exact mm|exact cc|apply here].
Qed.
Definition choice:=alternatives true.
Definition choice_ren:=alternatives_ren true.
Definition at_shape G:=at_binary G true.
Definition classify G:=both_shapes G true.
End ArithmeticFusedOccurrenceCopyChoice.
Print Assumptions ArithmeticFusedOccurrenceCopyChoice.classify.
