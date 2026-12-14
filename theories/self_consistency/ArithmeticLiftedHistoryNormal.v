(** The observed histories use the shared lifted pass graph allocated once
    for the whole history. The initial occurrence requires only its typing
    origin. All subsequent lifted edges are proved by the pass. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticNormalHistorySyntax ArithmeticUniformSweepInduction ArithmeticUniformSweepSite ArithmeticUniformHistoryStamp ArithmeticUniformHistoryNormal ArithmeticLiftedPassStorage ArithmeticLiftedPassInvariant ArithmeticLiftedPassRules ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticLiftedHistoryNormal.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation live:=ArithmeticUniformHistoryStamp.live.
Local Abbreviation deco:=ArithmeticLiftedPassInvariant.decorate.
Local Abbreviation ready:=ArithmeticLiftedPassStorage.ready.
Local Abbreviation allowed:=ArithmeticUniformSweepSite.allowed.
Local Abbreviation rn:=rename_term.
Definition initial G A p d n t g (V:derives G (live A p d n t g)):derives G (live (deco A) p d n t g).
Proof.
 eapply ArithmeticUniformHistoryStamp.open_live;[exact V|];intros K f l h m E;rewrite ArithmeticUniformHistoryStamp.live_ren.
 eapply ArithmeticUniformHistoryStamp.pack;[pose proof (m _ (and_left _ _ _ V)) as sc;unfold ArithmeticUniformSweepInduction.scope in sc;rewrite ArithmeticCheckerFacts.fact_rename in sc;exact sc|apply and_intro;[eapply and_left;exact E|apply ArithmeticLiftedPassInvariant.origin_in;eapply and_right;exact E]].
Defined.
Theorem fresh G A p q n t u len H g Z (T:ArithmeticLiftedPassRules.typing A)
 (U:derives G (ArithmeticUniformSweepSite.supplied p q len))(C:derives G (allowed A p q))(R:derives G (ready p q))
 (I:derives G (live A p len n t g))(O:derives G (ArithmeticNormalHistorySyntax.history (q 0)(q 5) n t u len H))
 (use:forall K f N,ArithmeticSourceModelWitnesses.extends G K f->derives K (ArithmeticHereditaryNormalSetup.conditions N)->derives K (ArithmeticHereditaryNormalSyntax.normal N (rn f n)(rn f u))->derives K (rename_formula f Z)):derives G Z.
Proof. exact (ArithmeticUniformHistoryNormal.fresh G (deco A) p q n t u len H g Z (ArithmeticLiftedPassRules.rules A T) U (ArithmeticLiftedPassInvariant.permit G A p q C R) (initial _ _ _ _ _ _ _ I) O use). Qed.
End ArithmeticLiftedHistoryNormal.
Print Assumptions ArithmeticLiftedHistoryNormal.fresh.
