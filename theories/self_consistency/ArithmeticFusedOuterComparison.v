(** Compare a genuine compact replacement with the original raw singleton
    substitution/readback. Choose enough space for the two normal quotations
    and for transporting both accepted workers to a common table. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedSingleSetup ArithmeticTypedLiftSetup ArithmeticIdentityReplaceSetup ArithmeticIdentityReplaceSyntax ArithmeticHereditaryCarrier
 ArithmeticVariableListBounds ArithmeticElementaryIdentityExport ArithmeticTypedSourceTransfer ArithmeticTypedSourceSingletonReadback
 ArithmeticTypedSourceSubstituteReadback ArithmeticTypedSourceLeafPackets ArithmeticNeutralClassifierReadback ArithmeticWorkerSourceScope
 ArithmeticFusedDomainQuotation ArithmeticPolynomialWorkerScope ArithmeticFusedOuterCompareRows ArithmeticTypedModelSyntax
 ArithmeticBinaryConstructors ArithmeticFusedZeroSelection ArithmeticFusedZeroModelChoice ArithmeticSuccessorDeductions.
Module ArithmeticFusedOuterComparison.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=(binary GExtend).
Local Abbreviation src:=ArithmeticTypedSingleSetup.source. Local Abbreviation idp:=ArithmeticTypedSingleSetup.identity.
Local Abbreviation NF:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation rep:=ArithmeticTypedEnvironmentSyntax.replaced.
Local Abbreviation id:=ArithmeticIdentityReplaceSyntax.identity. Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Abbreviation idcap H:=(ArithmeticIdentityReplaceSetup.syntax_bound (idp H)).
Local Abbreviation heads:=ArithmeticTypedSourceSingletonReadback.heads.
Local Abbreviation rhs P n U t u x h:=(ArithmeticNeutralClassifierReadback.pair (syntax_bound P) (syntax_table P) (normal_bound P) (normal_table P) n U t u x h).
Local Abbreviation fits:=ArithmeticTypedSourceLeafPackets.fits.
Local Abbreviation inst0:=ArithmeticTypedModelSyntax.instance.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let r:=constr:(and_right _ _ _ H) in field r].
Definition demand H K n I U t u x h v:=And (ArithmeticTypedSingleSetup.conditions H) (And (conditions K)
 (And (id (idp H) n I) (And (NF (src H) n U) (And (NF (src H) (Succ n) t)
 (And (rep K (Succ Zero) n (ext I U) t v) (rhs (src H) n U t u x h)))))).
Lemma demand_ren H K n I U t u x h v f:rename_formula f (demand H K n I U t u x h v)=demand
 (ArithmeticTypedSingleSetup.rename_parameters f H) (rename_parameters f K) (rn f n) (rn f I) (rn f U) (rn f t) (rn f u) (rn f x) (rn f h) (rn f v).
Proof. unfold demand;cbn [rename_formula];rewrite ArithmeticTypedSingleSetup.conditions_rename,conditions_rename,
 ArithmeticIdentityReplaceSyntax.identity_rename,!ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticTypedEnvironmentSyntax.replaced_rename,
 ArithmeticBinaryConstructors.binary_rename,ArithmeticNeutralClassifierReadback.pair_ren;reflexivity. Qed.
Definition extent n U t:=sum [Succ n;U;t].
Definition budget H K n I U t:=let P:=src H in let d:=extent n U t in
 sum [syntax_bound P;normal_bound P;ArithmeticWorkerSourceScope.head_limit P;syntax_bound K;worker_bound K;idcap H;
 ArithmeticVariableListBounds.limit n;ArithmeticPolynomialWorkerScope.capacity d;ArithmeticFusedDomainQuotation.capacity d;
 sum (heads n I U U)].
Lemma sum_ren xs f:rn f (sum xs)=sum (map (rn f) xs).
Proof. induction xs;cbn [sum fold_right map rename_term] in *;congruence. Qed.
Lemma budget_ren H K n I U t f:rn f (budget H K n I U t)=budget (ArithmeticTypedSingleSetup.rename_parameters f H)
 (rename_parameters f K) (rn f n) (rn f I) (rn f U) (rn f t).
Proof. unfold budget;rewrite sum_ren.
 cbn [map];rewrite ArithmeticWorkerSourceScope.head_limit_rename,ArithmeticVariableListBounds.limit_rename,
 ArithmeticPolynomialWorkerScope.capacity_rename,ArithmeticFusedDomainQuotation.capacity_rename,sum_ren,
 ArithmeticTypedSourceSubstituteReadback.heads_rename;unfold extent,sum;cbn [fold_right rename_term];reflexivity. Qed.
Section Selected.
Variables (G:list formula) (H:ArithmeticTypedSingleSetup.parameters) (K:parameters) (n I U t u x h v R N T A:term).
Let P:=src H. Let w:=budget H K n I U t. Let L:=inst0 w R N T A. Let d:=extent n U t.
Variables (inputs:derives G (demand H K n I U t u x h v)) (m:derives G (ArithmeticTypedModelSyntax.point w R N T A)).
Let hs:=and_left _ _ _ inputs. Let mk:=and_left _ _ _ (and_right _ _ _ inputs).
Let ml:=ArithmeticTypedModelSyntax.ready _ _ _ _ _ _ m.
Let mp:=ArithmeticTypedLiftSetup.source_model _ _ (ArithmeticTypedSingleSetup.models _ _ hs).
Let im:=ArithmeticTypedSingleSetup.identity_model _ _ hs.
Local Ltac pick:=unfold w,budget;ArithmeticFusedZeroSelection.pick.
Local Ltac syn:=eapply transitive;[|apply ArithmeticTypedModelSyntax.syntax_cover];pick.
Local Ltac norm:=eapply transitive;[|apply ArithmeticTypedModelSyntax.normal_cover];pick.
Definition include_source:derives G (ArithmeticTypedSourceTransfer.includes P L).
Proof. apply and_intro;[exact (ArithmeticTypedSourceTransfer.joint _ _ mp)|apply and_intro;[exact (ArithmeticTypedSourceTransfer.joint _ _ ml)|apply and_intro;[syn|norm]]]. Defined.
Definition accepted:derives G (ArithmeticFusedOuterCompareRows.rows P L n I U t u x h v).
Proof.
 unfold demand in inputs.
 assert (identity:derives G (ArithmeticTypedSourceSingletonReadback.worker L ArithmeticHereditaryProgram.Identity [n;I])).
 { eapply ArithmeticHereditaryCarrier.two_model_fact;[| |exact (ArithmeticIdentityReplaceSetup.original_model _ _ im)|exact (original_model _ _ ml)|
   exact (ArithmeticIdentityReplaceSetup.source_model _ _ im)|exact (worker_model _ _ ml)|field inputs];[pick|syn]. }
 unfold ArithmeticFusedOuterCompareRows.rows;apply and_intro;[exact ml|apply and_intro;[exact include_source|]].
 apply and_intro;[|apply and_intro;[|apply and_intro;[exact identity|]]].
 1,2:eapply (ArithmeticWorkerSourceScope.from_normal G P);[exact mp|exact (original_model _ _ ml)|syn|syn|field inputs].
 apply and_intro;[eapply (ArithmeticElementaryIdentityExport.identity_scope G n);[exact (original_model _ _ ml)|exact (worker_model _ _ ml)|syn|pick|apply reflexive|exact identity]|].
 apply and_intro;[|apply and_intro].
 - unfold heads;cbn [fits];repeat apply and_intro;try apply eq_reflexivity.
   all:eapply transitive with (t:=sum (heads n I U U));[unfold heads;ArithmeticFusedZeroSelection.pick|pick].
 - eapply ArithmeticHereditaryCarrier.two_model_fact;[| |exact (original_model _ _ mk)|exact (original_model _ _ ml)|exact (worker_model _ _ mk)|exact (worker_model _ _ ml)|field inputs];[pick|syn].
 - field inputs.
Defined.
Definition compare:derives G (Eq u v).
Proof.
 eapply (ArithmeticFusedOuterCompareRows.compare G P L n I U t u x h v);[exact accepted| |].
 all:eapply (ArithmeticFusedDomainQuotation.quote G L d);[exact ml|syn|norm| | |].
 - eapply transitive;[apply successor_right,reflexive|];unfold d,extent;ArithmeticFusedZeroSelection.pick.
 - unfold d,extent;ArithmeticFusedZeroSelection.pick.
 - eapply (ArithmeticTypedSourceTransfer.auxiliary G P L ArithmeticNormalizedProgram.Normal);[exact include_source|unfold demand in inputs;field inputs].
 - unfold d,extent;ArithmeticFusedZeroSelection.pick.
 - unfold d,extent;ArithmeticFusedZeroSelection.pick.
 - eapply (ArithmeticTypedSourceTransfer.auxiliary G P L ArithmeticNormalizedProgram.Normal);[exact include_source|unfold demand in inputs;field inputs].
Defined.
End Selected.
Definition identify G H K n I U t u x h v (r:derives G (demand H K n I U t u x h v)):derives G (Eq u v).
Proof.
 eapply (ArithmeticFusedZeroModelChoice.typed G (budget H K n I U t));intros J f move R N T A m limits.
 rewrite budget_ren in m. pose proof (move _ r) as inp;rewrite demand_ren in inp.
 exact (compare _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ inp m).
Defined.
End ArithmeticFusedOuterComparison.
Print Assumptions ArithmeticFusedOuterComparison.identify.
