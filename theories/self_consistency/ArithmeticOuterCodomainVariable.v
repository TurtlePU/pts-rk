(** A successor variable used as a codomain has a sort classifier. Inverting
    its accepted lookup in the extended context identifies the predecessor's
    actual declaration in the parent, without a supplementary source lookup. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticHornCases ArithmeticLookupCases ArithmeticCallArguments ArithmeticFormulaActions ArithmeticArgumentPruning
 ArithmeticFactTransport ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds ArithmeticAuxiliaryTypingConstructors ArithmeticSelectedVariableClassifier ArithmeticSelectedCodomainLeaves
 ArithmeticTypedSourceTransfer ArithmeticTypedSourceParallelContractum ArithmeticParallelPassObservation ArithmeticOuterVariableEndpoint ArithmeticVariableEndpointTyping ArithmeticTypingContext ArithmeticCallBounds.
Module ArithmeticOuterCodomainVariable.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation srt:=(unary TSort).
Local Abbreviation var:=(unary TVar).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation ty:=ArithmeticNormalizedProgram.Typing.
Local Abbreviation raw P op xs:=(fact (syntax_table P)(Succ(syntax_bound P)) op xs).
Local Abbreviation sorted:=ArithmeticSelectedCodomainLeaves.sorted.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation rn:=rename_term.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Opaque iterate.
Local Ltac fields:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Local Ltac carry m H law:=let z:=fresh in pose proof (m _ H) as z;rewrite law in z;exact z.
Definition lookup_sort G W R D A i b (M:derives G (model W R (Succ W))) (L:derives G (fact R (Succ W) Lookup [ext D A;Succ i;srt b])):
 derives G (fact R (Succ W) Lookup [D;i;srt b]).
Proof.
 eapply ArithmeticHornCases.checker;[|exact M|eapply and_left;exact L|eapply and_right;exact L].
 change (ArithmeticHornCases.branches [lookup_zero;lookup_successor] G W R (Succ W) (invoke Lookup [ext D A;Succ i;srt b]) (fact R (Succ W) Lookup [D;i;srt b])).
 split;[apply ArithmeticLookupCases.zero_rejects_successor|split;[|exact tt]];unfold ArithmeticHornCases.branch,raise;rewrite fact_rename.
 pose proof (push 5 W G _ M) as mm;unfold raise in mm;rewrite model_rename in mm.
 match goal with |-derives ?K _=>let hd:=constr:(invoke Lookup [ext D A;Succ i;srt b]) in
 pose proof (ArithmeticLookupCases.details K true R (Succ W) D A (Succ i) (srt b) (here _ _)) as f;
 pose proof (ArithmeticLookupCases.lookup_premise K R (Succ W) hd (here _ _)) as lc;
 pose proof (ArithmeticLookupCases.shift_premise K true R (Succ W) hd (here _ _)) as sc;
 assert (ix:derives K (Eq (Var 2) (up 5 i))) by (eapply imp_elim;[apply arithmetic,successor_injective|eapply and_left;do 2 eapply and_right;exact f]);
 assert (sh:derives K (fact (up 5 R)(Succ(up 5 W)) Shift [Zero;Var 3;srt(up 5 b)]))
 by (eapply ArithmeticCallArguments.three_equal;[apply eq_reflexivity|apply eq_reflexivity| |exact sc];pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ f))) as e;unfold up in e;rewrite ArithmeticArgumentPruning.unary_rename in e;exact e);
 pose proof (ArithmeticSelectedCodomainLeaves.sort_input _ _ _ _ _ _ _ (under _ _ _ mm) sh) as sort_eq end.
 cbn [map];rewrite ArithmeticArgumentPruning.unary_rename;eapply ArithmeticCallArguments.three_equal;[eapply and_left;exact f|exact ix|exact sort_eq|exact lc].
Qed.
Lemma sorted_ren P n D z b f:rename_formula f (sorted P n D z b)=sorted (rename_parameters f P)(rn f n)(rn f D)(rn f z)(rn f b).
Proof. unfold sorted;cbn [rename_formula];rewrite typing_rename,normal_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Theorem reenter G P Q q W n D A C x b a i L r z (MP:derives G (conditions P)) (MQ:derives G (conditions Q)) (I:derives G (inc P Q)) (F:derives G (frame q))
 (RW:derives G (Le (normal_bound P) W)) (BS:derives G (Le (iterate 384 W)(syntax_bound Q))) (BN:derives G (Le (iterate 384 W)(normal_bound Q)))
 (TC:derives G (typing P (Succ n)(ext D A) C (srt b))) (TX:derives G (typing P n D x A)) (E:derives G (Eq C (var a))) (N:derives G (raw P Natural [a;Succ i]))
 (H:derives G (next q n C x L r z)):derives G (sorted Q n D z b).
Proof.
 assert (tv:derives G (typing P (Succ n)(ext D A)(var a)(srt b))) by (eapply ArithmeticFactTransport.transport;[|exact TC];fields).
 pose proof (ArithmeticSelectedVariableClassifier.at_index _ _ _ _ _ _ _ MP N tv) as info.
 pose proof (ArithmeticDiscreteOrder.reflects _ _ _ (and_left _ _ _ info)) as range.
 pose proof (lookup_sort _ _ _ _ _ _ _ (original_model _ _ MP) (and_right _ _ _ info)) as lk.
 pose proof (ArithmeticTypedSourceTransfer.numeric _ _ _ Lookup _ I lk) as lq.
 pose proof (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ I N) as nv.
 pose proof (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Wf _ I (ArithmeticTypingContext.typing_context _ _ _ _ _ _ _ _ _ (normal_model _ _ MP) TX)) as wf.
 assert (nn:derives G (Le n W)) by (eapply transitive;[exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field _ _ _ ty [n;D;x;A] 0 TX)|exact RW]).
 assert (dd:derives G (Le D W)) by (eapply transitive;[exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field _ _ _ ty [n;D;x;A] 1 TX)|exact RW]).
 assert (bb:derives G (Le (srt b) W)) by (eapply transitive;[exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field _ _ _ ty [Succ n;ext D A;C;srt b] 3 TC)|exact RW]).
 eapply (ArithmeticVariableEndpointTyping.select G Q i W);[exact MQ|eapply transitive;[eapply ArithmeticCallBounds.forget_successor;exact range|exact nn]|eapply transitive;[apply (height_monotone 128 384);lia|exact BS]|].
 intros J f code m nc bc;rewrite sorted_ren.
 pose proof (m _ MQ) as mq;rewrite conditions_rename in mq.
 pose proof (m _ BS) as bs;cbn [rename_formula] in bs;rewrite iterate_rename in bs.
 pose proof (m _ BN) as bn;cbn [rename_formula] in bn;rewrite iterate_rename in bn.
 assert (bound:derives J (Le (ArithmeticVariableEndpointTyping.cost (rn f n)(rn f D) code (srt (rn f b))) (iterate 384 (rn f W)))).
 { rewrite (iterate_add 256 128);eapply ArithmeticVariableEndpointTyping.room;[| |exact bc|].
   - eapply transitive;[exact (m _ nn)|apply increasing].
   - eapply transitive;[exact (m _ dd)|apply increasing].
   - pose proof (m _ bb) as k;cbn [rename_formula] in k;rewrite ArithmeticArgumentPruning.unary_rename in k;eapply transitive;[exact k|apply increasing]. }
 assert (vty:derives J (And (typing (rename_parameters f Q)(rn f n)(rn f D)(var code)(srt (rn f b)))(normal (rename_parameters f Q)(rn f n)(var code)))).
 { eapply ArithmeticVariableEndpointTyping.at_code;[exact mq|carry m wf ArithmeticNormalizedFacts.fact_rename|exact nc| |exact (m _ range)|exact bound|exact bs|exact bn].
   pose proof (m _ lq) as l;rewrite fact_rename in l;cbn [map] in l;rewrite ArithmeticArgumentPruning.unary_rename in l;exact l. }
 assert (zz:derives J (Eq (rn f z)(var code))).
 { eapply (ArithmeticOuterVariableEndpoint.pinned J (rename_parameters f Q)(ren f q)(rn f n)(rn f C)(rn f a) code (rn f i)(rn f x)(rn f L)(rn f r)(rn f z));
   [exact mq|carry m F ArithmeticParallelPassObservation.frame_rename| |carry m nv fact_rename|exact nc|eapply and_right;exact vty|carry m H ArithmeticTypedSourceParallelContractum.next_rename].
   pose proof (m _ E) as e;cbn [rename_formula] in e;rewrite ArithmeticArgumentPruning.unary_rename in e;exact e. }
 pose proof (symmetry _ _ _ zz) as vz;apply and_intro;eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ vty)| |exact (and_right _ _ _ vty)];fields.
Qed.
End ArithmeticOuterCodomainVariable.
Print Assumptions ArithmeticOuterCodomainVariable.reenter.
