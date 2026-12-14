(** A normal value reached by one optional parallel development is the
    value of the actual greedy sweep. The two developments, the scope
    witness and the proof of normality may use independent finite tables. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticParallelPassObservation ArithmeticSuperdevelopment ArithmeticWorkerBodyParallelProgram ArithmeticSuperdevelopmentComparisonSupply
 ArithmeticTypedSourceLocalTriangle ArithmeticNormalReductionRigidity ArithmeticProjectedRawInput ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticGuardedSweepAbsorption.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation super:=ArithmeticSuperdevelopment.model. Local Abbreviation pass:=ArithmeticWorkerBodyParallelProgram.pass.
Local Abbreviation fr:=ArithmeticParallelPassObservation.frame. Local Abbreviation obs:=ArithmeticParallelPassObservation.obs.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Theorem triangle G p V C R H n t u v Z (m:derives G (model C R (Succ C)))(s:derives G (super V R (Succ C) H))
 (frame:derives G (fr p))(source:sc G n t)(selected:derives G (pass V H n t u))(greedy:derives G (obs p n t v))
 (use:forall J f,mv G J f->forall A T D,derives J (model A T (Succ A))->derives J (super A T (Succ A) D)->
 derives J (pass A D (rn f n)(rn f u)(rn f v))->derives J (rename_formula f Z)):derives G Z.
Proof.
 destruct source as [J [T [MJ scope]]]. eapply (ArithmeticSuperdevelopmentComparisonSupply.supply G (Add n t)).
 intros K f A S H1 B F move MS MH MF raw width scopes square.
 pose proof (move _ m) as m0;rewrite model_rename in m0. pose proof (move _ s) as s0;rewrite ArithmeticSuperdevelopment.model_rename in s0.
 pose proof (move _ MJ) as mj;rewrite model_rename in mj. pose proof (move _ scope) as sc0;rewrite fact_rename in sc0.
 pose proof (move _ frame) as p0;rewrite ArithmeticParallelPassObservation.frame_rename in p0.
 pose proof (move _ selected) as e;rewrite ArithmeticWorkerBodyParallelProgram.pass_rename in e.
 pose proof (move _ greedy) as o;rewrite ArithmeticParallelPassObservation.obs_rename in o.
 pose proof (ArithmeticTypedSourceLocalTriangle.triangle K (rn f (Add n t)) (ArithmeticParallelPassObservation.ren f p) _ _ _ _ A A S H1 B F _ _ _ _ _ _
 m0 s0 MS MH MF mj p0 raw width scopes square (reflexive _ _) sc0 e o) as residual.
 exact (use K f move A S H1 MS MH residual).
Qed.
Theorem one G N p V C R H n t u v (M:derives G (conditions N))(m:derives G (model C R (Succ C)))(s:derives G (super V R (Succ C) H))
 (frame:derives G (fr p))(source:sc G n t)(selected:derives G (pass V H n t u))(greedy:derives G (obs p n t v))(normal:derives G (nf N n u)):
 derives G (Eq u v).
Proof.
 eapply (triangle G p V C R H n t u v _ m s frame source selected greedy);intros K f move A S H1 MS MH residual.
 pose proof (move _ M) as mm;rewrite conditions_rename in mm. pose proof (move _ normal) as nu;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nu.
 exact (ArithmeticNormalReductionRigidity.normal_fixed K ArithmeticNormalReductionRigidity.Single A S (Succ A) Zero Zero _ _ _ _ _ H1 _ _ _
 (normal_model _ _ mm) MH residual (or_left _ _ _ nu)).
Qed.
End ArithmeticGuardedSweepAbsorption.
Print Assumptions ArithmeticGuardedSweepAbsorption.triangle.
Print Assumptions ArithmeticGuardedSweepAbsorption.one.
