(** Traverse a kept binder at a virtual prefix. The bounded insertion
    inductively supplies the extended context size and the cutoff increases
    on the body in the same finite graph. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticCallCongruence ArithmeticFactTransport ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticAuxiliaryTypingConstructors ArithmeticTypedEnvironmentSyntax
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetReamount ArithmeticTypingOffsetCarrier ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetModels ArithmeticTypingOffsetInsertion ArithmeticTypingOffsetHeads ArithmeticTypingOffsetOperations ArithmeticTypingOffsetTransport ArithmeticTypingOffsetResults ArithmeticOffsetContextData ArithmeticOffsetSubstitutionSetup
 ArithmeticFusedFutureInsertions ArithmeticFusedFutureEntry.
Module ArithmeticFusedFutureInsertionBinder.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation world:=ArithmeticFusedFutureInsertions.world.
Local Abbreviation possible:=ArithmeticFusedFutureInsertions.possible.
Local Abbreviation every:=ArithmeticFusedFutureInsertions.all.
Local Abbreviation tr:=ArithmeticTypingOffsetReamount.at_amount.
Local Abbreviation cert:=ArithmeticTypingOffsetSetup.conditions.
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation out:=ArithmeticFusedFutureEntry.readout.
Local Abbreviation ctx P n D:=(fact (scope_table P) (Succ (scope_bound P)) Context [n;D]).
Local Abbreviation nf P n t:=(fact (src_aux P) (Succ (src_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [n;t]).
Local Abbreviation grd P g i:=(fact (src_original P) (Succ (src_bound P)) Natural [g;i]).
Local Abbreviation ext X A:=(binary GExtend X A).
Local Abbreviation sort i:=(unary TSort i).
Local Abbreviation ins P I n D k E:=(ArithmeticOffsetContextData.insertion I (Succ (context_bound P)) n D k E).
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let X:=constr:(and_right _ _ _ H) in field X].
Definition admissible G P d I n D k E (hp:derives G (cert P)) (loc:derives G (world P d I n D k E)):derives G (cert (tr P d I)).
Proof. eapply ArithmeticTypingOffsetReamount.ready;[exact hp|field loc|field loc]. Defined.
Definition grade_shift G P d I n D k E g i (hp:derives G (cert P)) (loc:derives G (world P d I n D k E))
 (sc:derives G (ctx P n D)) (hn:derives G (grd P g i)) (small:derives G (Le (sort g) (src_bound P))):
 derives G (off P k d (sort g) (sort g)).
Proof.
 pose proof (admissible _ _ _ _ _ _ _ _ hp loc) as m.
 eapply (ArithmeticTypingOffsetOperations.classifier_offset _ (tr P d I) k g i);[exact m| | |exact hn].
 - eapply transitive;[exact (ArithmeticTypingOffsetTransport.cutoff _ (tr P d I) n D k E m ltac:(field loc))|].
   eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound G (scope_table P) (Succ (scope_bound P)) Context [n;D] 0 sc)|exact (ArithmeticTypingOffsetModels.scope_input_bound _ P hp)].
 - exact (transitive _ _ _ _ small (ArithmeticTypingOffsetModels.source_input_bound _ P hp)).
Defined.
Definition extend G P d I n D k E A A' g i (hp:derives G (cert P)) (loc:derives G (world P d I n D k E))
 (child_ctx:derives G (ctx P (Succ n) (ext D A))) (sh:derives G (off P k d A A'))
 (hn:derives G (nf P n A)) (hg:derives G (grd P g i)) (ht:derives G (ty (out P) (Add n d) E A' (sort g))):
 derives G (world P d I (Succ n) (ext D A) (Succ k) (ext E A')).
Proof.
 pose (Q:=tr P d I);pose proof (admissible _ _ _ _ _ _ _ _ hp loc) as m.
 pose proof (ArithmeticTypingOffsetTransport.lift_insertion G Q n D k E A A' m ltac:(field loc) child_ctx sh) as child.
 pose proof (ArithmeticTypingOffsetHeads.wf_head G Q (Succ n) (ext D A) (Succ k) (ext E A') m child child_ctx) as size.
 assert (normal:derives G (fact (out_aux P) (Succ (out_aux_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [Add n d;A'])) by
 (exact (ArithmeticTypingOffsetHeads.normal_preserved G Q n k A A' m (ArithmeticTypingOffsetTransport.cutoff G Q n D k E m ltac:(field loc)) hn sh)).
 assert (sw:derives G (fact (out_aux P) (Succ (out_aux_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [Succ (Add n d);ext E A'])).
 { eapply (ArithmeticAuxiliaryTypingConstructors.wf_extension G (out_bound P) (out_aux_bound P) (out_original P) (out_aux P) (Add n d) E A' g i);
   [exact (ArithmeticTypingOffsetSetup.target_auxiliary _ Q m)|exact (ArithmeticTypingOffsetSetup.original_auxiliary_capacity _ Q m)|exact ht|exact normal|exact (ArithmeticTypingOffsetModels.old_fact G Q Natural [g;i] m hg)|].
   eapply left_equality;[|exact size]. apply ArithmeticFactTransport.call_equal;split;[apply ArithmeticSuccessorDeductions.left_successor|split;[apply eq_reflexivity|exact tt]]. }
 unfold world;do 3 (apply and_intro;[field loc|]);apply and_intro;[exact child|].
 eapply ArithmeticFactTransport.transport;[|exact sw];split;[apply symmetry,ArithmeticSuccessorDeductions.left_successor|split;[apply eq_reflexivity|exact tt]].
Defined.
Definition under G P d I n D k E A A' g i (hp:derives G (cert P)) (loc:derives G (world P d I n D k E))
 (sc:derives G (ctx P n D)) (child_ctx:derives G (ctx P (Succ n) (ext D A))) (sh:derives G (off P k d A A'))
 (hn:derives G (nf P n A)) (hg:derives G (grd P g i)) (small:derives G (Le (sort g) (src_bound P))) (earlier:derives G (every P n D A (sort g))):
 derives G (world P d I (Succ n) (ext D A) (Succ k) (ext E A')).
Proof. eapply extend;[exact hp|exact loc|exact child_ctx|exact sh|exact hn|exact hg|].
 eapply (ArithmeticFusedFutureInsertions.use _ P n D A (sort g) d I k E);[exact earlier|unfold possible;apply and_intro;[exact loc|apply and_intro;[exact sh|exact (grade_shift _ _ _ _ _ _ _ _ _ _ hp loc sc hg small)]]].
Defined.
End ArithmeticFusedFutureInsertionBinder.
Print Assumptions ArithmeticFusedFutureInsertionBinder.under.
