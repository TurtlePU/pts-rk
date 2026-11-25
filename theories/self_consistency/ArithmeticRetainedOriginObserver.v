(** Complete the recovered earlier typing/normality table to the existing
    observer interface. Its unused source worker has carrier zero; both
    auxiliary tables are actual least models and all interface bounds are
    derived. No normalization or application result is assumed. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticBoundedBlockMapping ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticHereditaryFacts ArithmeticEnvironmentInvariantProgram ArithmeticFiniteSetActions ArithmeticPairDeductions
 ArithmeticCallBounds ArithmeticStructuralCallBounds ArithmeticNumeralDeductions ArithmeticAdditionOrder
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticNormalCallBounds ArithmeticNormalEnvironmentBounds
 ArithmeticNormalEnvironmentShiftSyntax ArithmeticRawNormalRecoverySyntax ArithmeticScopeCarrier
 ArithmeticHereditaryNormalSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels
 ArithmeticTypingOffsetOrigin ArithmeticRetainedNormalOrigin.
Module ArithmeticRetainedOriginObserver.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Definition depth:=Succ (Add Zero Zero).
Definition entry:=invoke Context [depth;Zero].
Definition observer P Q J I:=ArithmeticHereditaryNormalSetup.HereditaryNormalParameters
 (scope_bound P) (ArithmeticRetainedNormalOrigin.budget P) Zero entry (scope_table P) Q J I.
Definition complete P Q:=BEx (ArithmeticFiniteSetActions.capacity (Succ Zero))
 (BEx (ArithmeticFiniteSetActions.capacity (Succ entry))
  (ArithmeticHereditaryNormalSetup.conditions (observer (up_parameters 2 P) (up 2 Q) (Var 1) (Var 0)))).
Lemma depth_ren f:rename_term f depth=depth. Proof. reflexivity. Qed.
Lemma entry_ren f:rename_term f entry=entry.
Proof. unfold entry;rewrite ArithmeticCallSyntax.ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Lemma twice P:rename_parameters (fun i=>1+i) (rename_parameters (fun i=>1+i) P)=up_parameters 2 P.
Proof. unfold up_parameters,rename_parameters;rewrite map_parameters_compose;apply map_parameters_ext;intro t;
 rewrite ArithmeticEquality.rename_term_comp;reflexivity. Qed.
Lemma term_twice t:rename_term (fun i=>1+i) (rename_term (fun i=>1+i) t)=up 2 t.
Proof. rewrite ArithmeticEquality.rename_term_comp;reflexivity. Qed.
Lemma observer_ren P Q J I f:ArithmeticHereditaryNormalSetup.rename_parameters f (observer P Q J I)=
 observer (rename_parameters f P) (rename_term f Q) (rename_term f J) (rename_term f I).
Proof. unfold observer,ArithmeticHereditaryNormalSetup.rename_parameters,ArithmeticHereditaryNormalSetup.map_parameters;
 cbn [ArithmeticHereditaryNormalSetup.syntax_bound ArithmeticHereditaryNormalSetup.normal_bound ArithmeticHereditaryNormalSetup.worker_bound
 ArithmeticHereditaryNormalSetup.entry_bound ArithmeticHereditaryNormalSetup.syntax_table ArithmeticHereditaryNormalSetup.normal_table
 ArithmeticHereditaryNormalSetup.worker_table ArithmeticHereditaryNormalSetup.entry_table];rewrite ArithmeticRetainedNormalOrigin.budget_ren,entry_ren;reflexivity. Qed.
Definition positive G op xs:derives G (Le (Succ Zero) (invoke op xs)).
Proof. eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,zero|apply ArithmeticPairDeductions.left_bound]. Defined.
Definition source_positive G P m D t A (H:derives G (ArithmeticTypingOffsetOrigin.origin P m D t A)):
 derives G (Le (Succ Zero) (src_bound P)).
Proof. eapply transitive;[apply positive|apply ArithmeticDiscreteOrder.reflects;exact (and_left _ _ _ H)]. Defined.
Definition cover G P (HP:derives G (ArithmeticTypingOffsetSetup.conditions P)) (H:derives G (Le (Succ Zero) (src_bound P))):
 derives G (ArithmeticNormalEnvironmentBounds.cover (scope_bound P) (ArithmeticRetainedNormalOrigin.budget P) Zero entry (Add Zero Zero)).
Proof.
 assert (ds:derives G (Le depth (Add (src_bound P) (src_bound P)))).
 { eapply left_equality;[apply symmetry,successor,arithmetic,addition_zero|].
   eapply transitive;[exact H|apply ArithmeticAdditionCancellation.extend_right]. }
 assert (dn:derives G (Le depth (scope_bound P))).
 { eapply left_equality;[apply symmetry,successor,arithmetic,addition_zero|].
   eapply transitive;[exact H|exact (ArithmeticTypingOffsetModels.source_scope_bound _ _ HP)]. }
 assert (sn:derives G (Le (invoke Scope [depth;Zero]) (scope_bound P))).
 { eapply transitive;[|exact (ArithmeticTypingOffsetSetup.typing_scope_capacity _ _ HP)].
   apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
   apply ArithmeticStructuralCallBounds.pair_monotone;[exact ds|].
   apply ArithmeticStructuralCallBounds.pair_monotone;[apply zero|apply reflexive]. }
 unfold ArithmeticNormalEnvironmentBounds.cover,ArithmeticNormalEnvironmentShiftSyntax.bounds.
 apply and_intro.
 - eapply transitive;[|exact sn].
   apply ArithmeticStructuralCallBounds.pair_monotone;[apply ArithmeticNumeralDeductions.order;cbn;lia|].
   apply ArithmeticStructuralCallBounds.pair_monotone;[apply zero|apply reflexive].
 - apply and_intro;[exact sn|apply and_intro;[|apply reflexive]].
   eapply transitive;[|unfold ArithmeticRetainedNormalOrigin.budget;apply ArithmeticDigitBounds.extend_left].
   unfold ArithmeticNormalCallBounds.both_head,ArithmeticRawNormalRecoverySyntax.limit.
   apply ArithmeticAdditionOrder.monotone;apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive| |apply reflexive|];
   apply ArithmeticStructuralCallBounds.pair_monotone;[exact dn| |exact dn|];
   apply ArithmeticStructuralCallBounds.pair_monotone;[apply zero|apply reflexive|apply zero|apply reflexive].
Defined.
Definition ready G P Q J I (HP:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (H:derives G (Le (Succ Zero) (src_bound P))) (HQ:derives G (ArithmeticRetainedNormalOrigin.model P Q))
 (HJ:derives G (ArithmeticHereditaryFacts.model Zero (scope_table P) (Succ (scope_bound P)) J (Succ Zero)))
 (HI:derives G (ArithmeticEnvironmentInvariantProgram.model Lookup entry Q (Succ (ArithmeticRetainedNormalOrigin.budget P)) I (Succ entry))):
 derives G (ArithmeticHereditaryNormalSetup.conditions (observer P Q J I)).
Proof. apply and_intro;[exact (ArithmeticTypingOffsetModels.scope_original _ _ HP)|].
 do 3 (apply and_intro;[assumption|]);apply and_intro;[exact (cover G P HP H)|apply eq_reflexivity]. Defined.
Definition construct G P Q (HP:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (H:derives G (Le (Succ Zero) (src_bound P))) (HQ:derives G (ArithmeticRetainedNormalOrigin.model P Q)):
 derives G (complete P Q).
Proof.
 (** The two witnesses have different bounds, so carry the fixed premises
     by ordinary renaming/weakening instead of a uniform block context. *)
 unfold complete.
 eapply (ArithmeticBoundedBlockMapping.map_block 1 (ArithmeticFiniteSetActions.capacity (Succ Zero)));
 [|exact (ArithmeticHereditaryFacts.exists_model G Zero (scope_table P) (Succ (scope_bound P)) (Succ Zero))].
 match goal with |-derives (?A0::?K) _=>
 pose (move:=fun X (x:derives G X)=>under _ A0 _ (push 1 (ArithmeticFiniteSetActions.capacity (Succ Zero)) G X x)) end.
 pose proof (move _ HP) as hp;unfold raise in hp;rewrite ArithmeticTypingOffsetSetup.conditions_rename in hp.
 pose proof (move _ H) as hh;unfold raise in hh.
 pose proof (move _ HQ) as hq;unfold raise in hq;rewrite ArithmeticRetainedNormalOrigin.model_ren in hq.
 match goal with |-derives ?K _=>pose proof (here _ _:derives K
  (ArithmeticHereditaryFacts.model Zero (shift_term (scope_table P)) (Succ (shift_term (scope_bound P))) (Var 0) (Succ Zero))) as hj end.
 pose proof (push 1 (ArithmeticFiniteSetActions.capacity (Succ entry)) _ _ hp) as hp1;unfold raise in hp1;rewrite ArithmeticTypingOffsetSetup.conditions_rename in hp1.
 pose proof (push 1 (ArithmeticFiniteSetActions.capacity (Succ entry)) _ _ hh) as hh1.
 pose proof (push 1 (ArithmeticFiniteSetActions.capacity (Succ entry)) _ _ hq) as hq1;unfold raise in hq1;rewrite ArithmeticRetainedNormalOrigin.model_ren in hq1.
 pose proof (push 1 (ArithmeticFiniteSetActions.capacity (Succ entry)) _ _ hj) as hj1;unfold raise in hj1;rewrite ArithmeticHereditaryFacts.model_rename in hj1.
 rewrite twice in hp1,hq1;rewrite term_twice in hq1.
 unfold raise in hh1;cbn [rename_formula rename_term] in hh1;rewrite term_twice in hh1.
 cbn [rename_term] in hj1;change (shift_term (scope_table P)) with (rename_term (fun i=>1+i) (scope_table P)) in hj1;
 change (shift_term (scope_bound P)) with (rename_term (fun i=>1+i) (scope_bound P)) in hj1;rewrite !term_twice in hj1.
 eapply (ArithmeticBoundedBlockMapping.map_block 1 (ArithmeticFiniteSetActions.capacity (Succ entry)));
 [|exact (ArithmeticEnvironmentInvariantProgram.exists_model _ Lookup entry (shift_term Q)
  (Succ (ArithmeticRetainedNormalOrigin.budget (rename_parameters Datatypes.S P))) (Succ entry))].
 eapply ready;[apply under;exact hp1|apply under;exact hh1|apply under;exact hq1|apply under;exact hj1|].
 match goal with |-derives (?A0::?K) _=>pose proof (here K A0) as hi end.
 match goal with |-derives ?K _=>set (Gamma:=K) in hi |- * end.
 change (shift_term (Succ (ArithmeticRetainedNormalOrigin.budget (rename_parameters Datatypes.S P)))) with
  (Succ (rename_term Datatypes.S (ArithmeticRetainedNormalOrigin.budget (rename_parameters Datatypes.S P)))) in hi.
 rewrite ArithmeticRetainedNormalOrigin.budget_ren,twice in hi.
 change (shift_term (shift_term Q)) with (rename_term (fun i=>1+i) (rename_term (fun i=>1+i) Q)) in hi.
 rewrite term_twice in hi;exact hi.
Defined.
Definition result_positive G P Q m D d u V (H:derives G (ArithmeticRetainedNormalOrigin.result P Q m D d u V)):
 derives G (Le (Succ Zero) (src_bound P)).
Proof.
 eapply (eliminate 2 (src_bound P));[|exact H].
 unfold raise;cbn [rename_formula rename_term].
 eapply (source_positive _ (up_parameters 2 P));eapply and_left;eapply and_left;eapply and_left;apply here.
Defined.
Definition certificate P m D d u V:=BEx (ArithmeticFiniteSetActions.capacity (Succ (ArithmeticRetainedNormalOrigin.budget P)))
 (And (ArithmeticRetainedNormalOrigin.model (rename_parameters Datatypes.S P) (Var 0))
 (And (ArithmeticRetainedNormalOrigin.result (rename_parameters Datatypes.S P) (Var 0)
  (shift_term m) (shift_term D) (shift_term d) (shift_term u) (shift_term V))
  (complete (rename_parameters Datatypes.S P) (Var 0)))).
Definition promote G P m D d u V (HP:derives G (ArithmeticTypingOffsetSetup.conditions P))
 (H:derives G (ArithmeticRetainedNormalOrigin.certificate P m D d u V)):
 derives G (certificate P m D d u V).
Proof.
 pose (B:=ArithmeticFiniteSetActions.capacity (Succ (ArithmeticRetainedNormalOrigin.budget P))).
 pose proof (push 1 B G _ HP) as pp;unfold raise in pp;rewrite ArithmeticTypingOffsetSetup.conditions_rename in pp.
 unfold certificate;eapply (ArithmeticBoundedBlockMapping.map_block 1 B);[|exact H].
 apply and_intro;[eapply and_left;apply here|apply and_intro;[eapply and_right;apply here|]].
 eapply construct;[apply under;exact pp| |].
 - eapply result_positive;eapply and_right;apply here.
 - eapply and_left;apply here.
Defined.
End ArithmeticRetainedOriginObserver.
Print Assumptions ArithmeticRetainedOriginObserver.cover.
Print Assumptions ArithmeticRetainedOriginObserver.construct.
Print Assumptions ArithmeticRetainedOriginObserver.promote.
