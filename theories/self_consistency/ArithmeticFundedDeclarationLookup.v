(** Every in-range declaration can be selected in the original source
    prefix. The source-tree reserve pays for recovering its raw context
    and all the shifts in its actual lookup. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticStructuralCallBounds ArithmeticCallSyntax ArithmeticContextLookupComplete ArithmeticContextLookupModelSyntax
 ArithmeticTypedSourceCanonicalGrade ArithmeticFusedContextRecovery ArithmeticOriginalModelExistence ArithmeticTermTowerBounds ArithmeticTypedSourceImagePrefix
 ArithmeticHereditaryNormalSetup ArithmeticTypedSourceImages ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax ArithmeticSourceModelWitnesses
 ArithmeticBoundedBlockMapping ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticFusedZeroFrameWitnesses ArithmeticClauseFormula ArithmeticDomainSyntax ArithmeticEquality
 ArithmeticWorkerBodyLabelledLambda ArithmeticTypedSourcePackets ArithmeticTypedSourceTransfer ArithmeticTypedSourceBinderPackets.
Module ArithmeticFundedDeclarationLookup.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation rn:=rename_term.
Local Abbreviation compact:=ArithmeticTypedSourceCanonicalGrade.compact.
Local Abbreviation query_limit:=ArithmeticTypedSourceCanonicalGrade.query_limit.
Local Abbreviation workspace:=ArithmeticTypedSourceCanonicalGrade.workspace.
Local Abbreviation offset:=ArithmeticContextLookupModelSyntax.offset_limit.
Local Abbreviation certificate:=ArithmeticContextLookupComplete.certificate.
Local Abbreviation prefix:=ArithmeticTypedSourceImagePrefix.prefix.
Local Abbreviation selected:=ArithmeticTypedSourceImagePrefix.selected.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal.
Local Opaque ArithmeticTermTowerBounds.iterate.
Definition raw G K W R n C i (M:derives G (model W R (Succ W))) (C0:derives G (fact R (Succ W) Context [n;C]))
 (BN:derives G (Le n K)) (BC:derives G (Le C K)) (cap:derives G (Le (ArithmeticTermTowerBounds.iterate 177 K) W)) (I:derives G (Le (Succ i) n)):
 derives G (certificate (offset (compact K)) W R C i).
Proof.
 assert (QB:derives G (Le (invoke Context [n;C]) (query_limit K))) by (repeat first [apply reflexive|exact BN|exact BC|apply ArithmeticStructuralCallBounds.pair_monotone]).
 pose proof (transitive _ _ _ _ (ArithmeticTypedSourceCanonicalGrade.workspace_tower G K) cap) as cost.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G (compact K) (Succ (compact K)))|].
 match goal with |- derives (?U::?J) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G U);pose proof (and_right _ _ _ (here J U)) as sm end.
 pose proof (m _ M) as mm;rewrite model_rename in mm;pose proof (m _ C0) as cc;rewrite fact_rename in cc.
 pose proof (m _ cost) as paid;cbn [rename_formula] in paid;unfold workspace in paid;rewrite ArithmeticContextLookupModelSyntax.completion_limit_rename in paid.
 pose proof (m _ QB) as bound;cbn [rename_formula] in bound;rewrite ArithmeticCallSyntax.invoke_rename in bound.
 unfold shift_formula;rewrite ArithmeticContextLookupComplete.certificate_rename,ArithmeticContextLookupModelSyntax.offset_limit_rename.
 eapply ArithmeticContextLookupComplete.complete;[exact sm|exact mm|exact paid| |exact (m _ I)].
 eapply ArithmeticFusedContextRecovery.recover;[exact mm|exact sm| |exact cc|exact bound].
 unfold shift_term,compact;rewrite ArithmeticFusedContextRecovery.capacity_rename;apply reflexive.
Qed.
Definition furnished P K n C i:=BEx (offset (compact K)) (selected (rename_parameters S P) (shift_term n) (shift_term C) (shift_term i) (Var 0)).
Theorem select G P K W R n C D i (M:derives G (model W R (Succ W))) (C0:derives G (fact R (Succ W) Context [n;C]))
 (BN:derives G (Le n K)) (BC:derives G (Le C K)) (cap:derives G (Le (ArithmeticTermTowerBounds.iterate 177 K) W)) (I:derives G (Le (Succ i) n))
 (P0:derives G (prefix W R P n C D)):derives G (furnished P K n D i).
Proof. pose proof (raw G K W R n C i M C0 BN BC cap I) as h;unfold furnished.
 refine (ArithmeticBoundedBlockMapping.map_block 1 (offset (compact K)) G _ _ _ h);eapply ArithmeticTypedSourceImagePrefix.select_at;[|apply here].
 do 2 apply under;pose proof (renaming _ _ S P0) as p;rewrite ArithmeticTypedSourceImagePrefix.prefix_rename in p;exact p.
Qed.
Theorem observe G P K n D i F (H:derives G (furnished P K n D i))
 (use:forall J f U a v,ext G J f->derives J (lookup (rename_parameters f P) (rn f D) (rn f i) U)->
  derives J (norm (rename_parameters f P) (rn f n) U)->derives J (sorted (rename_parameters f P) (rn f n) (rn f D) U a v)->derives J (rename_formula f F)):derives G F.
Proof. eapply ex_elim;[exact H|];match goal with |-derives (?X::?J) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G X);pose proof (and_right _ _ _ (here J X)) as sel end.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact sel];unfold ArithmeticQuantifierBlocks.raise,shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 match type of sel with derives ?Previous _=>match goal with |-derives (?X::?J) _=>pose (move:=ArithmeticFusedZeroFrameWitnesses.raised 5 (ArithmeticTypedSourcePackets.bound (rename_parameters S P)) Previous X);pose proof (here J X) as dec end end.
 set (f:=fun i=>5+i);set (g:=fun i=>f(S i)).
 assert (action:rename_parameters f (rename_parameters S P)=rename_parameters g P).
 { unfold g,rename_parameters;rewrite map_parameters_compose;apply map_parameters_ext;intro t;exact (ArithmeticEquality.rename_term_comp t f S). }
 eapply (use _ g (Var 4) (Var 1) (Var 0));[intros A d;unfold g;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact (move _ (m _ d))| | |].
 all:rewrite <-action;unfold g;rewrite <-?(ArithmeticEquality.rename_term_comp D f S),<-?(ArithmeticEquality.rename_term_comp i f S),<-?(ArithmeticEquality.rename_term_comp n f S).
 - eapply and_left;exact dec.
 - eapply ArithmeticTypedSourceImages.normal_value;do 2 eapply and_right;exact dec.
 - apply and_intro;[eapply ArithmeticTypedSourceImages.typed;do 2 eapply and_right;exact dec|eapply and_left;eapply and_right;exact dec].
Qed.
End ArithmeticFundedDeclarationLookup.
Print Assumptions ArithmeticFundedDeclarationLookup.raw.
Print Assumptions ArithmeticFundedDeclarationLookup.observe.
