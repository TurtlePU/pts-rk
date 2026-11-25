(** Choose all auxiliary tables before following the observed application. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticModelTelescope ArithmeticHeadPathProgram ArithmeticStandardProgram
 ArithmeticStandardOffsetSetup ArithmeticTypingOffsetParameters ArithmeticFusedFutureGuardedWorld ArithmeticFusedZeroFrameWitnesses
 ArithmeticFusedPathAnnotation ArithmeticSubstitutionModelRecovery ArithmeticFusedIndexedProductStart ArithmeticFusedIndexedApplicationInputs
 ArithmeticFusedIndexedApplicationSeed ArithmeticFusedIndexedApplicationModels ArithmeticFusedIndexedApplicationSquare
 ArithmeticFusedIndexedApplicationAssembly ArithmeticElementaryNaturalityResult.
Module ArithmeticFusedIndexedApplicationRun.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation vv f v:=(fun k=>rn f (v k)).
Local Abbreviation ren:=ArithmeticFusedFutureGuardedWorld.ren. Local Abbreviation core:=ArithmeticFusedFutureGuardedWorld.core.
Local Abbreviation price:=ArithmeticFusedFutureGuardedWorld.price. Local Abbreviation std q:=(ArithmeticTypingOffsetParameters.standards q).
Local Abbreviation size q:=(ArithmeticStandardOffsetSetup.src_bound (std q)). Local Abbreviation aux q:=(ArithmeticStandardOffsetSetup.src_aux (std q)).
Local Abbreviation rs:=ArithmeticSubstitutionModelRecovery.size. Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation nf:=ArithmeticFusedPathAnnotation.normal. Local Abbreviation fixed:=ArithmeticFusedIndexedApplicationInputs.fixed.
Local Abbreviation children:=ArithmeticFusedIndexedApplicationInputs.children. Local Abbreviation result:=ArithmeticFusedIndexedApplicationInputs.result.
Local Abbreviation models:=ArithmeticFusedIndexedApplicationModels.models. Local Abbreviation costs:=ArithmeticFusedIndexedApplicationModels.costs.
Local Abbreviation sq:=ArithmeticFusedIndexedApplicationSquare.state.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let t:=constr:(and_right _ _ _ h) in field t].
Definition tables P (v:nat->term) R T X D Z:=models (v 15) (rs (price P)) (size (core P)) (aux (core P)) R T X D Z.
Lemma tables_ren P v R T X D Z f:rename_formula f (tables P v R T X D Z)=tables (ren f P) (vv f v) (rn f R) (rn f T) (rn f X) (rn f D) (rn f Z).
Proof. unfold tables,models;cbn [rename_formula];rewrite !ArithmeticModelTelescope.certificate_rename;
 cbn [ArithmeticModelTelescope.map_request];rewrite ArithmeticSubstitutionModelRecovery.size_rename;reflexivity. Qed.
Definition seeded G P (v:nat->term) R T X D Z j s (q:=core P) (c:=v 15) (w:=v 0) (n:=v 4)
 (num:derives G (fixed P v)) (obs:derives G (children P v)) (mt:derives G (tables P v R T X D Z))
 (row:derives G (sq q (price P) c n (v 7) (v 9) (v 10) j s)):derives G (result P v).
Proof.
 eapply (ArithmeticFusedIndexedProductStart.with_tables G q w n (v 8));[field num|eapply and_left;field obs| |eapply and_right;field obs|].
 - eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|field obs].
 - intros J f mv nt st opened;rewrite ArithmeticFusedIndexedApplicationInputs.result_ren.
   pose proof (mv _ num) as nm;rewrite ArithmeticFusedIndexedApplicationInputs.fixed_ren in nm.
   pose proof (mv _ obs) as ob;rewrite ArithmeticFusedIndexedApplicationInputs.children_ren in ob.
   pose proof (mv _ mt) as m;rewrite tables_ren in m. pose proof (mv _ row) as r;rewrite ArithmeticFusedIndexedApplicationSquare.state_ren in r.
   rewrite ArithmeticFusedIndexedProductStart.node_size_ren,ArithmeticFusedIndexedProductStart.sort_size_ren in opened.
   exact (ArithmeticFusedIndexedApplicationAssembly.at_start J (ren f P) (vv f v) _ _ _ _ _ (rn f j) (rn f s) nt st nm ob m r opened).
Defined.
Definition selected G P (v:nat->term) R T X D Z K (q:=core P) (c:=v 15)
 (num:derives G (fixed P v)) (obs:derives G (children P v)) (mt:derives G (tables P v R T X D Z))
 (mk:derives G (costs q K)) (actual:derives G (ArithmeticElementaryNaturalityResult.result c R c T (v 4) (v 7) (v 9) (v 10))):
 derives G (result P v).
Proof.
 eapply (ArithmeticFusedIndexedApplicationSeed.at_tables G q (price P) c R T (v 4) (v 7) (v 9) (v 10) K);
 [field num|exact mk|field mt|field mt|field num|exact actual|].
 intros J f mv j s row;rewrite ArithmeticFusedIndexedApplicationInputs.result_ren.
 pose proof (mv _ num) as nm;rewrite ArithmeticFusedIndexedApplicationInputs.fixed_ren in nm.
 pose proof (mv _ obs) as ob;rewrite ArithmeticFusedIndexedApplicationInputs.children_ren in ob.
 pose proof (mv _ mt) as m;rewrite tables_ren in m.
 exact (seeded J (ren f P) (vv f v) _ _ _ _ _ j s nm ob m row).
Defined.
Definition available G (v:nat->term):=forall H f,move G H f->forall R T,let c:=rn f (v 15) in derives H (model c R (Succ c))->
 derives H (ArithmeticNormalizedFacts.model c R (Succ c) T (Succ c))->derives H (ArithmeticElementaryNaturalityResult.result c R c T
 (rn f (v 4)) (rn f (v 7)) (rn f (v 9)) (rn f (v 10))).
Definition application G P (v:nat->term) (q:=core P) (num:derives G (fixed P v)) (obs:derives G (children P v)) (read:available G v):
 derives G (result P v).
Proof.
 eapply (ArithmeticFusedIndexedApplicationModels.choose G (v 15) (rs (price P)) (size q) (aux q));intros H f mv R T X D Z mt.
 rewrite ArithmeticFusedIndexedApplicationInputs.result_ren. pose proof (mv _ num) as nm;rewrite ArithmeticFusedIndexedApplicationInputs.fixed_ren in nm.
 pose proof (mv _ obs) as ob;rewrite ArithmeticFusedIndexedApplicationInputs.children_ren in ob.
 rewrite ArithmeticSubstitutionModelRecovery.size_rename in mt;change (derives H (tables (ren f P) (vv f v) R T X D Z)) in mt.
 pose proof (read H f mv R T ltac:(field mt) ltac:(field mt)) as done0.
 eapply (ArithmeticFusedIndexedApplicationModels.cost H (core (ren f P)));intros J g go K mk;rewrite ArithmeticFusedIndexedApplicationInputs.result_ren.
 pose proof (go _ nm) as nm';rewrite ArithmeticFusedIndexedApplicationInputs.fixed_ren in nm'.
 pose proof (go _ ob) as ob';rewrite ArithmeticFusedIndexedApplicationInputs.children_ren in ob'.
 pose proof (go _ mt) as mt';rewrite tables_ren in mt'. pose proof (go _ done0) as actual;rewrite ArithmeticElementaryNaturalityResult.result_rename in actual.
 exact (selected J (ren g (ren f P)) (vv g (vv f v)) _ _ _ _ _ K nm' ob' mt' mk actual).
Defined.
End ArithmeticFusedIndexedApplicationRun.
Print Assumptions ArithmeticFusedIndexedApplicationRun.application.
