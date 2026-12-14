From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedModelSyntax ArithmeticTypingOffsetParameters ArithmeticProjectedBinderWeakening ArithmeticProjectedBinderBudget ArithmeticProjectedBinderOffsets
 ArithmeticOffsetOutputObserver ArithmeticProductEndpointTyping ArithmeticSelectedCodomainLeaves ArithmeticSortEndpointTyping ArithmeticFactTransport
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticSourceModelWitnesses ArithmeticParallelPassObservation ArithmeticLambdaWorkerProfile
 ArithmeticParallelNormalEndpoint ArithmeticOperationLeaves ArithmeticTypingLeafValues ArithmeticTypedSourceLeafPackets.
From PTSrk.SelfConsistency Require Import ArithmeticTypingOffsetModels ArithmeticVariableEndpointTyping ArithmeticSubstitutionVariableValues ArithmeticProjectedSortedHeads ArithmeticParallelPassBounds ArithmeticTypedSourceSuperReplayHeight ArithmeticModelCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticSortedLookupMap ArithmeticSortedLookupExtension ArithmeticProjectedSortedVariables ArithmeticProjectedSortedLookup ArithmeticSelectedVariableClassifier ArithmeticVariableIndexObservation ArithmeticMaximumFunctionality ArithmeticDiscreteOrder ArithmeticAuxiliaryTypingConstructors ArithmeticPairDeductions ArithmeticCallBounds.
Module ArithmeticProjectedSortedVariableCase.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation alloc:=ArithmeticProjectedBinderBudget.allocation.
Local Abbreviation rn:=rename_term.
Local Abbreviation ren:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation srcRen:=ArithmeticHereditaryNormalSetup.rename_parameters.
Local Abbreviation dst F:=(HereditaryNormalParameters (out_bound F)(out_aux_bound F) Zero Zero (out_original F)(out_aux F) Zero Zero).
Local Abbreviation full F T A:=(HereditaryNormalParameters (out_bound F)(out_aux_bound F) Zero (ArithmeticTypedModelSyntax.entry_limit Zero)(out_original F)(out_aux F) T A).
Local Abbreviation raw P op xs:=(fact (syntax_table P)(Succ(syntax_bound P)) op xs).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation extend:=(binary GExtend).
Local Abbreviation typed:=ArithmeticProjectedBinderWeakening.typed.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation wf:=ArithmeticTypedSourceLeafPackets.wf.
Local Abbreviation fr:=ArithmeticParallelPassObservation.frame.
Local Abbreviation pre:=ArithmeticLambdaWorkerProfile.prefix.
Local Abbreviation width:=ArithmeticProjectedBinderBudget.depth.
Local Opaque iterate.
Local Ltac fields:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Local Abbreviation var:=(unary TVar).
Local Abbreviation wb:=ArithmeticParallelPassBounds.raw.
Local Abbreviation rad v:=(iterate 475 v).
Local Ltac mv m H rw:=let k:=fresh in pose proof (m _ H) as k;rewrite rw in k;exact k.
Local Abbreviation map0 P F:=(ArithmeticSortedLookupMap.mapped (syntax_bound P)(syntax_table P)(out_bound F)(out_original F)).
Local Abbreviation grp xs:=(fold_right And (Eq Zero Zero) xs).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Lemma grp_ren xs f:rename_formula f (grp xs)=grp (map (rename_formula f) xs).
Proof. induction xs as [|a xs IH];cbn [fold_right map rename_formula];[reflexivity|rewrite IH;reflexivity]. Qed.
Local Opaque conditions ArithmeticProjectedBinderBudget.allocation ArithmeticSortedLookupMap.mapped ArithmeticProjectedBinderWeakening.typed ArithmeticTypedEnvironmentSyntax.typing ArithmeticLambdaWorkerProfile.prefix ArithmeticParallelPassObservation.frame model fact.
Module AtCarrier.
Definition problem P F v n D d C x V t c cv y z q r W R:=grp
 [alloc F v;conditions P;Le (syntax_bound P) v;Le (normal_bound P) v;Le n (width v);Le D (width v);Le d n;
 wf (dst F) n D;map0 P F C D d V;typed (dst F) n D x V;ty P (Succ n) C t(srt c);raw P Natural [c;cv];
 model W R (Succ W);Le W (out_bound F);fact R (Succ W) Substitute [d;x;t;y];fr q;pre (q 0)(q 5) n y z r].
Lemma problem_ren P F v n D d C x V t c cv y z q r W R f:rename_formula f (problem P F v n D d C x V t c cv y z q r W R)=problem (srcRen f P)(ren f F)(rn f v)(rn f n)(rn f D)(rn f d)(rn f C)(rn f x)(rn f V)(rn f t)(rn f c)(rn f cv)(rn f y)(rn f z)(ArithmeticParallelPassObservation.ren f q)(rn f r)(rn f W)(rn f R).
Proof.
 unfold problem;rewrite grp_ren;cbn [map].
 rewrite ArithmeticProjectedBinderBudget.allocation_ren,conditions_rename,ArithmeticSortedLookupMap.mapped_ren,ArithmeticProjectedBinderWeakening.typed_ren,ArithmeticTypedEnvironmentSyntax.typing_rename,model_rename,ArithmeticParallelPassObservation.frame_rename,ArithmeticLambdaWorkerProfile.prefix_rename.
 unfold wf,ArithmeticNormalizedFacts.fact;rewrite !fact_rename;cbn [map rename_formula rename_term];rewrite !ArithmeticArgumentPruning.unary_rename;unfold width;rewrite !iterate_rename;reflexivity.
Qed.
Definition inputs P F v n D d C x V a c cv y z q r W R:=problem P F v n D d C x V (var a) c cv y z q r W R.
Lemma inputs_ren P F v n D d C x V a c cv y z q r W R f:rename_formula f (inputs P F v n D d C x V a c cv y z q r W R)=inputs (srcRen f P)(ren f F)(rn f v)(rn f n)(rn f D)(rn f d)(rn f C)(rn f x)(rn f V)(rn f a)(rn f c)(rn f cv)(rn f y)(rn f z)(ArithmeticParallelPassObservation.ren f q)(rn f r)(rn f W)(rn f R).
Proof. unfold inputs;rewrite problem_ren,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Local Transparent ArithmeticTypedEnvironmentSyntax.typing.

Definition equal G P F v n D d C x V t u c cv y z q r W R (H:derives G (problem P F v n D d C x V t c cv y z q r W R)) (E:derives G (Eq t u)):derives G (problem P F v n D d C x V u c cv y z q r W R).
Proof.
 assert (tt:derives G (ty P (Succ n) C t (srt c))) by (get H).
 assert (ss:derives G (fact R (Succ W) Substitute [d;x;t;y])) by (get H).
 assert (tu:derives G (ty P (Succ n) C u (srt c))) by (eapply ArithmeticFactTransport.transport;[|exact tt];fields).
 assert (su:derives G (fact R (Succ W) Substitute [d;x;u;y])) by (eapply ArithmeticFactTransport.transport;[|exact ss];fields).
 unfold problem;cbn [fold_right];repeat first [exact tu|exact su|solve [get H]|apply and_intro|apply eq_reflexivity].
Qed.
Section Observed.
Variables (G:list formula) (P:ArithmeticHereditaryNormalSetup.parameters) (F:ArithmeticTypingOffsetParameters.parameters) (v n D d C x V a c cv y z:term) (q:nat->term) (r W R:term).
Hypothesis H:derives G (inputs P F v n D d C x V a c cv y z q r W R).
Local Definition M:derives G (alloc F v):=ltac:(get H).
Local Definition MP:derives G (conditions P):=ltac:(get H).
Local Definition BS:derives G (Le (syntax_bound P) v):=ltac:(get H).
Local Definition BN:derives G (Le (normal_bound P) v):=ltac:(get H).
Local Definition TC:derives G (ty P (Succ n) C (var a)(srt c)):=ltac:(get H).
Local Definition NC:derives G (raw P Natural [c;cv]):=ltac:(get H).
Local Definition subrow:derives G (raw (dst F) Substitute [d;x;var a;y]).
Proof. eapply (ArithmeticModelCarrier.original_fact G W (out_bound F) R (out_original F));[get H|get H|exact (ArithmeticTypingOffsetModels.target_original _ _ (and_left _ _ _ M))|get H]. Qed.
Local Definition LK:derives G (map0 P F C D d V):=ltac:(get H).
Local Definition nv i (N:derives G (raw P Natural [a;i])):derives G (raw (dst F) Natural [a;i]).
Proof. eapply ArithmeticModelCarrier.original_fact;[exact (ArithmeticProjectedSortedLookup.smaller _ _ _ _ M BS)|exact (original_model _ _ MP)|eapply ArithmeticTypingOffsetModels.target_original;eapply and_left;exact M|exact N]. Qed.
Local Definition widen t (T:derives G (Le t (width v))):derives G (Le t (rad v)).
Proof. eapply transitive;[exact T|apply (height_monotone 347 475);lia]. Qed.
Local Definition ac:derives G (Le a (rad v)).
Proof. eapply transitive;[eapply ArithmeticCallBounds.forget_successor;apply ArithmeticPairDeductions.right_bound|eapply transitive;[exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field _ _ _ ArithmeticNormalizedProgram.Typing [Succ n;C;var a;srt c] 2 TC)|eapply transitive;[exact BN|apply increasing]]]. Qed.
Local Definition cc:derives G (Le (srt c)(rad v)).
Proof. eapply transitive;[exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field _ _ _ ArithmeticNormalizedProgram.Typing [Succ n;C;var a;srt c] 3 TC)|eapply transitive;[exact BN|apply increasing]]. Qed.
Local Definition choose i (N:derives G (raw P Natural [a;i])):=ArithmeticSelectedVariableClassifier.at_index _ _ _ _ _ _ _ MP N TC.
Local Definition row i (N:derives G (raw P Natural [a;i])):=ArithmeticSortedLookupMap.at_index _ _ _ _ _ _ _ _ _ i c cv LK (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Natural [a;i] 1 N)) NC.
Definition below i (N:derives G (raw P Natural [a;i])) (B:derives G (Le (Succ i) d)):derives G (typed (dst F) n D z (srt c)).
Proof.
 eapply (ArithmeticProjectedSortedVariables.InOutput.below G F v n D a c d x y z r q);[exact M|exact subrow|get H|get H|apply widen;get H|apply widen;get H|exact cc|get H|exact ac|exact (nv _ N)|exact B|eapply transitive;[exact B|get H]|].
 eapply imp_elim;[eapply imp_elim;[eapply and_left;exact (row _ N)|exact B]|eapply and_right;exact (choose _ N)].
Qed.
Definition selected (N:derives G (raw P Natural [a;d])):derives G (typed (dst F) n D z (srt c)).
Proof.
 eapply (ArithmeticProjectedSortedVariables.InOutput.selected G F v n D a c d x y z r q);[exact M|exact subrow|get H|get H|exact (nv _ N)|get H|].
 eapply imp_elim;[eapply and_left;eapply and_right;exact (row _ N)|eapply and_right;exact (choose _ N)].
Qed.
Definition older i (N:derives G (raw P Natural [a;Succ i])) (B:derives G (Le d i)):derives G (typed (dst F) n D z (srt c)).
Proof.
 pose proof (choose _ N) as info;pose proof (ArithmeticDiscreteOrder.reflects _ _ _ (and_left _ _ _ info)) as range.
 pose proof (ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Natural [a;Succ i] 1 N))) as ib.
 pose proof (ArithmeticSortedLookupMap.at_index _ _ _ _ _ _ _ _ _ i c cv LK ib NC) as rr.
 eapply (ArithmeticProjectedSortedVariables.InOutput.above G F v n D a c d x y z r q);[exact M|exact subrow|get H|get H|apply widen;get H|apply widen;get H|exact cc|get H| |exact (nv _ N)|exact B|exact range|].
 - eapply transitive;[eapply ArithmeticCallBounds.forget_successor;exact range|get H].
 - eapply imp_elim;[eapply imp_elim;[do 2 eapply and_right;exact rr|exact B]|eapply and_right;exact info].
Qed.
End Observed.
Local Ltac irreducible:=rewrite ArithmeticProjectedBinderWeakening.typed_ren,ArithmeticArgumentPruning.unary_rename.
Definition greater G P F v n D d C x V a c cv y z q r W R i (H:derives G (inputs P F v n D d C x V a c cv y z q r W R))
 (N:derives G (raw P Natural [a;i])) (DI:derives G (Le (Succ d) i)):derives G (typed (dst F) n D z (srt c)).
Proof.
 eapply (ArithmeticSortedLookupExtension.split_index G i);[intros J f m eq0|intros J f j m eq0];irreducible.
 - apply false_elim;eapply imp_elim;[apply (ArithmeticDiscreteOrder.successor_impossible _ (rn f d))|eapply transitive;[eapply right_equality;[exact eq0|exact (m _ DI)]|apply zero]].
 - pose proof (m _ H) as h;rewrite inputs_ren in h;pose proof (m _ N) as nn;rewrite fact_rename in nn.
   eapply (older _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h j);[eapply ArithmeticFactTransport.transport;[|exact nn];fields|eapply ArithmeticDiscreteOrder.reflects;eapply right_equality;[exact eq0|exact (m _ DI)]].
Qed.
Definition at_index G P F v n D d C x V a c cv y z q r W R i (H:derives G (inputs P F v n D d C x V a c cv y z q r W R)) (N:derives G (raw P Natural [a;i])):
 derives G (typed (dst F) n D z (srt c)).
Proof.
 eapply or_elim;[exact (ArithmeticDiscreteOrder.compare G (Succ i) d)| |].
 - eapply (below _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (under _ _ _ H) i (under _ _ _ N));apply here.
 - eapply or_elim;[exact (ArithmeticDiscreteOrder.compare _ (Succ d) i)| |].
   + eapply (greater _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i);[apply under,under;exact H|apply under,under;exact N|apply here].
   + assert (eq0:derives (Le (Succ i)(Succ d)::Le (Succ d)(Succ i)::G) (Eq i d)) by (eapply ArithmeticMaximumFunctionality.antisymmetric;[apply ArithmeticDiscreteOrder.reflects,here|apply ArithmeticDiscreteOrder.reflects,under,here]).
     eapply (selected _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (under _ _ _ (under _ _ _ H)));eapply ArithmeticFactTransport.transport;[|apply under,under;exact N];fields.
Qed.
Theorem variable G P F v n D d C x V a c cv y z q r W R (H:derives G (inputs P F v n D d C x V a c cv y z q r W R)):derives G (typed (dst F) n D z (srt c)).
Proof.
 eapply (ArithmeticVariableIndexObservation.observe G P (Succ n) C a (srt c));[get H|get H|].
 intros J f i m nv;irreducible;pose proof (m _ H) as h;rewrite inputs_ren in h;eapply (at_index _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ i h nv).
Qed.
End AtCarrier.
Definition problem P F v n D d C x V t c cv y z q r R:=grp
 [alloc F v;conditions P;Le (syntax_bound P) v;Le (normal_bound P) v;Le n (width v);Le D (width v);Le d n;
 wf (dst F) n D;map0 P F C D d V;typed (dst F) n D x V;ty P (Succ n) C t(srt c);raw P Natural [c;cv];
 model (wb v) R (Succ(wb v));fact R (Succ(wb v)) Substitute [d;x;t;y];fr q;pre (q 0)(q 5) n y z r].
Lemma problem_ren P F v n D d C x V t c cv y z q r R f:rename_formula f (problem P F v n D d C x V t c cv y z q r R)=problem (srcRen f P)(ren f F)(rn f v)(rn f n)(rn f D)(rn f d)(rn f C)(rn f x)(rn f V)(rn f t)(rn f c)(rn f cv)(rn f y)(rn f z)(ArithmeticParallelPassObservation.ren f q)(rn f r)(rn f R).
Proof.
 unfold problem;rewrite grp_ren;cbn [map].
 rewrite ArithmeticProjectedBinderBudget.allocation_ren,conditions_rename,ArithmeticSortedLookupMap.mapped_ren,ArithmeticProjectedBinderWeakening.typed_ren,ArithmeticTypedEnvironmentSyntax.typing_rename,model_rename,ArithmeticParallelPassObservation.frame_rename,ArithmeticLambdaWorkerProfile.prefix_rename.
 unfold wf,ArithmeticNormalizedFacts.fact;rewrite !fact_rename;cbn [map rename_formula rename_term];rewrite !ArithmeticArgumentPruning.unary_rename,!ArithmeticParallelPassBounds.raw_rename;unfold width;rewrite !iterate_rename;reflexivity.
Qed.
Definition inputs P F v n D d C x V a c cv y z q r R:=problem P F v n D d C x V (var a) c cv y z q r R.
Lemma inputs_ren P F v n D d C x V a c cv y z q r R f:rename_formula f (inputs P F v n D d C x V a c cv y z q r R)=inputs (srcRen f P)(ren f F)(rn f v)(rn f n)(rn f D)(rn f d)(rn f C)(rn f x)(rn f V)(rn f a)(rn f c)(rn f cv)(rn f y)(rn f z)(ArithmeticParallelPassObservation.ren f q)(rn f r)(rn f R).
Proof. unfold inputs;rewrite problem_ren,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Local Transparent ArithmeticTypedEnvironmentSyntax.typing.

Definition equal G P F v n D d C x V t u c cv y z q r R (H:derives G (problem P F v n D d C x V t c cv y z q r R)) (E:derives G (Eq t u)):derives G (problem P F v n D d C x V u c cv y z q r R).
Proof.
 assert (tt:derives G (ty P (Succ n) C t (srt c))) by (get H).
 assert (ss:derives G (fact R (Succ(wb v)) Substitute [d;x;t;y])) by (get H).
 assert (tu:derives G (ty P (Succ n) C u (srt c))) by (eapply ArithmeticFactTransport.transport;[|exact tt];fields).
 assert (su:derives G (fact R (Succ(wb v)) Substitute [d;x;u;y])) by (eapply ArithmeticFactTransport.transport;[|exact ss];fields).
 unfold problem;cbn [fold_right];repeat first [exact tu|exact su|solve [get H]|apply and_intro|apply eq_reflexivity].
Qed.
Definition observed_inputs G P F v n D d C x V a c cv y z q r R (H:derives G (inputs P F v n D d C x V a c cv y z q r R)):
 derives G (AtCarrier.inputs P F v n D d C x V a c cv y z q r (wb v) R).
Proof.
 assert (ma:derives G (alloc F v)) by (get H).
 assert (bw:derives G (Le (wb v)(out_bound F))) by (eapply transitive;[apply ArithmeticTypedSourceSuperReplayHeight.syntax|eapply transitive;[apply (height_monotone 232 942);lia|eapply and_left;exact (ArithmeticOffsetOutputObserver.space _ _ _ ma)]]).
 unfold AtCarrier.inputs,AtCarrier.problem;cbn [fold_right];repeat first [exact bw|solve [get H]|apply and_intro|apply eq_reflexivity].
Qed.
Section Original.
Variables (G:list formula) (P:ArithmeticHereditaryNormalSetup.parameters) (F:ArithmeticTypingOffsetParameters.parameters) (v n D d C x V a c cv y z:term) (q:nat->term) (r R:term).
Hypothesis H:derives G (inputs P F v n D d C x V a c cv y z q r R).
Local Definition ready0:=observed_inputs G P F v n D d C x V a c cv y z q r R H.
Definition below:=AtCarrier.below G P F v n D d C x V a c cv y z q r (wb v) R ready0.
Definition selected:=AtCarrier.selected G P F v n D d C x V a c cv y z q r (wb v) R ready0.
Definition older:=AtCarrier.older G P F v n D d C x V a c cv y z q r (wb v) R ready0.
Definition variable:=AtCarrier.variable G P F v n D d C x V a c cv y z q r (wb v) R ready0.
End Original.
End ArithmeticProjectedSortedVariableCase.
Print Assumptions ArithmeticProjectedSortedVariableCase.variable.
