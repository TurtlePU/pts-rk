(** Consume each declaration observation either in its available checker
    or in one funded checker. Both methods use the same source traversal. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticCapturedBinderRows ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax
 ArithmeticDevelopedDeclarationRead ArithmeticDevelopedGapPrice ArithmeticCapturedBetaEndpoint ArithmeticTermTowerBounds ArithmeticProjectedRawInput.
Module ArithmeticDevelopedDeclarationMethods.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation diag:=ArithmeticDevelopedDeclarationRead.diagonal.
Definition fixed G K n k u X Z:=forall J f raw d V,mv G J f->
 derives J(row(rename_parameters f K)(rn f n)(rn f k)(rn f u)(rn f X)raw d V)->derives J(rename_formula f Z).
Definition methods G K n k u X Z:=(fixed G K n k u X Z * diag G n k u X Z)%type.
Definition later G K n k u X Z J f (h:methods G K n k u X Z)(m:mv G J f):
 methods J(rename_parameters f K)(rn f n)(rn f k)(rn f u)(rn f X)(rename_formula f Z).
Proof.
 destruct h as [one two];split.
 - intros L g raw d V more rd;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   rewrite ArithmeticCapturedBetaEndpoint.model_comp in rd;repeat rewrite rename_term_comp in rd;exact(one _ _ raw d V(join _ _ _ _ _ m more)rd).
 - intros L g P V more mp nf0 ev;rewrite ArithmeticDomainSyntax.rename_formula_comp. rewrite rename_term_comp in nf0;repeat rewrite rename_term_comp in ev.
   exact(two _ _ P V(join _ _ _ _ _ m more)mp nf0 ev).
Qed.
Definition any G K n k u X Z (mk:derives G(conditions K))(go:ArithmeticDevelopedDeclarationRead.output G n k u X Z):methods G K n k u X Z.
Proof.
 split;[|exact(ArithmeticDevelopedDeclarationRead.quoted _ _ _ _ _ _ go)]. intros J f raw d V move rd;eapply(go J f(rename_parameters f K)raw d V move);[rewrite <-conditions_rename;exact(move _ mk)|exact rd].
Qed.
Definition funded G K v n k u X Z (mk:derives G(conditions K))(s:derives G(Le(it 306 v)(syntax_bound K)))(a:derives G(Le(it 306 v)(normal_bound K)))
 (bn:derives G(Le n v))(bu:derives G(Le u v))(bx:derives G(Le X v))(go:fixed G K n k u X Z):methods G K n k u X Z.
Proof.
 split;[exact go|]. intros J f P V m mp nf0 compute;eapply(compute(rn f v)_ (m _ bn)(m _ bu)(m _ bx)).
 intros L g more val;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in val.
 pose(merged:=join _ _ _ _ _ m more). pose proof(merged _ mk)as model0;rewrite conditions_rename in model0.
 pose proof(more _ mp)as model1;rewrite conditions_rename in model1. pose proof(more _ nf0)as ny;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,rename_term_comp in ny.
 pose proof(merged _ s)as sy;cbn [rename_formula] in sy;rewrite ArithmeticTermTowerBounds.iterate_rename in sy.
 pose proof(merged _ a)as ay;cbn [rename_formula] in ay;rewrite ArithmeticTermTowerBounds.iterate_rename in ay.
 eapply(ArithmeticDevelopedGapPrice.fixed L(rename_parameters _ K)(rename_parameters g P)_ _ _ _ _ _ _ model0 model1 ny sy ay(merged _ bn)val).
 intros H l d next rd;rewrite ArithmeticDomainSyntax.rename_formula_comp,ArithmeticCapturedBetaEndpoint.model_comp in *;repeat rewrite rename_term_comp in rd.
 exact(go _ _ _ d _(join _ _ _ _ _ merged next)rd).
Qed.
End ArithmeticDevelopedDeclarationMethods.
Print Assumptions ArithmeticDevelopedDeclarationMethods.funded.
