(** Normality of the actual final digit when the last sweep fires a
    computed unit-grade function. Both child inputs may still reduce. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticFactTransport
 ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticFusedHigherUnitApplication ArithmeticFusedHigherUnitLambda ArithmeticApplicationResidualCases
 ArithmeticSourceBinderOffsets ArithmeticFusedZeroFrameWitnesses ArithmeticSubstitutionCrossModel.
Module ArithmeticFusedHigherUnitTerminal.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticParallelPassObservation.ArithmeticParallelPassObservation.
Local Abbreviation rn:=rename_term. Local Abbreviation lam:=(binary TLam). Local Abbreviation app:=(binary TApp).
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation cap:=ArithmeticApplicationResidualCases.capture. Local Abbreviation raw:=ArithmeticParallelPassViewSyntax.contracted.
Local Abbreviation arg:=ArithmeticSourceBinderOffsets.input. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Definition from_raw G P p n D V T a r A b W z X (mp:derives G (conditions P))(pm:derives G (frame p))
 (src:derives G (arg P n D V T a r))(low:derives G (Le r (Succ Zero)))(head:derives G (Eq V(lam A b)))
 (typed:derives G (ty P n D W A))(normal:derives G (nf P n W))(sub:derives G (raw p b W z))
 (use:forall J f N,mv G J f->derives J (conditions N)->derives J (nf N (rn f n)(rn f z))->derives J (rename_formula f X)):derives G X.
Proof.
 eapply ArithmeticFusedHigherUnitLambda.choose;[exact mp|exact src|exact low|exact head|exact typed|exact normal|].
 intros J f N u move model result nu. pose proof (move _ pm) as pm0;rewrite frame_rename in pm0.
 pose proof (move _ sub) as r0;rewrite ArithmeticParallelPassViewSyntax.contracted_rename in r0.
 pose (eq:=ArithmeticSubstitutionCrossModel.unique J (syntax_bound N)(syntax_table N)(rn f(p 2))(rn f(p 1)) Zero (rn f W)(rn f b)u (rn f z)
 (original_model _ _ model)(and_left _ _ _ pm0) result r0).
 eapply (use J f N move);[exact model|eapply ArithmeticFactTransport.transport;[|exact nu];split;[apply eq_reflexivity|split;[exact eq|exact tt]]].
Defined.
Theorem captured G P p q s h n D grade stamp T r z F V k x f a w W A b X (mp:derives G (conditions P))(pm:derives G (frame p))(sm:derives G (frame s))(hm:derives G (frame h))
 (run:derives G (cap p q s n r z F V k x f a))(unit:derives G (Eq k (Succ Zero)))(at_app:derives G (Eq x(app a w)))
 (operand:derives G (obs h n w W))(src:derives G (arg P n D V T stamp grade))(low:derives G (Le grade (Succ Zero)))(head:derives G (Eq V(lam A b)))
 (typed:derives G (ty P n D W A))(normal:derives G (nf P n W))
 (use:forall J g N,mv G J g->derives J (conditions N)->derives J (nf N (rn g n)(rn g z))->derives J (rename_formula g X)):derives G X.
Proof.
 eapply from_raw;[exact mp|exact pm|exact src|exact low|exact head|exact typed|exact normal| |exact use].
 eapply ArithmeticFusedHigherUnitApplication.captured;[exact pm|exact sm|exact hm|exact run|exact unit|exact at_app|exact operand|exact head].
Qed.
End ArithmeticFusedHigherUnitTerminal.
Print Assumptions ArithmeticFusedHigherUnitTerminal.captured.
