(** The unit edge used for a syntactic binder is an internally constructed
    insertion table. The same child has both the induction grade and the
    standing grade at which older slots are carried. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticFactTransport
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticTypingContext
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetInsertion
 ArithmeticTypingOffsetCarrier ArithmeticTypedOffsetPrefix ArithmeticTypedOffsetPrefixRebase ArithmeticFixedOriginInterpretation
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureEntry
 ArithmeticFusedFutureGuardedWorld ArithmeticFusedPrepaidBudget ArithmeticFusedPrepaidBinderWorld ArithmeticFusedGradedLookup
 ArithmeticFusedCapturedCompactImage ArithmeticFusedFramedNormal.
Module ArithmeticFusedIndexedLiftWorld.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module B:=ArithmeticFusedPrepaidBinderWorld.ArithmeticFusedPrepaidBinderWorld.
Module L:=ArithmeticFusedGradedLookup.ArithmeticFusedGradedLookup.
Module N:=ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation one:=(Succ Zero). Local Abbreviation ext:=(binary GExtend).
Local Abbreviation high:=ArithmeticFusedFutureEntry.readout.
Local Abbreviation sc q n X:=(ArithmeticCheckerFacts.fact (Q.scope_table q) (Succ (Q.scope_bound q)) Scope [n;X]).
Local Abbreviation norm q n X:=(ArithmeticNormalizedFacts.fact (Q.src_aux q) (Succ (Q.src_bound q)) ArithmeticNormalizedProgram.Normal [n;X]).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation grade q a i:=
 (ArithmeticCheckerFacts.fact (Q.out_original q) (Succ (Q.out_bound q)) Natural [a;i]).
Local Abbreviation rn:=shift_term.
Definition select G (P:W.parameters) (q:=W.core P) n D X a i seed g
 (mq:derives G (ArithmeticTypingOffsetSetup.conditions q)) (span:derives G (Le (W.reach P) (Q.amount q)))
 (base:derives G (Le (W.root P) n)) (room:derives G (W.room P)) (active:derives G (Le one (W.reach P)))
 (small:derives G (Le (ext D X) (ArithmeticFixedOriginInterpretation.seed q)))
 (look:derives G (L.state q seed g n D)) (nf:derives G (norm q n X)) (form:derives G (ty (high q) n D X (unary TSort a)))
 (gr:derives G (grade q a i)):derives G (B.selected P n D X).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ look)) as ctx.
 pose proof (ArithmeticTypingOffsetCarrier.normal_subject G q n X mq nf) as sx.
 pose proof (ArithmeticTypingOffsetInsertion.auxiliary_fact G q ArithmeticNormalizedProgram.Normal [n;X] mq nf) as nx.
 pose proof (ArithmeticTypingContext.typing_context G _ _ _ _ n D X (unary TSort a) (ArithmeticTypingOffsetSetup.target_auxiliary _ _ mq) form) as wf.
 eapply B.choose;[|exact active|exact small|].
 - apply and_intro;[exact mq|apply and_intro;[exact span|apply and_intro;[exact base|apply and_intro;[exact room|exact ctx]]]].
 - eapply (ArithmeticTypedOffsetPrefix.extension _ q n D Zero D X a i (Q.scope_bound q) (Q.scope_table q));
   [exact mq| |exact ctx|exact (ArithmeticTypedOffsetPrefixRebase.initial G q n D mq ctx wf)|
    exact (ArithmeticTypingOffsetModels.scope_original _ _ mq)|exact (ArithmeticTypingOffsetModels.scope_context_bound _ _ mq)|
    | | |exact gr|exact small].
   + eapply transitive;[exact active|eapply transitive;[exact span|exact (ArithmeticTypingOffsetModels.amount_input_bound _ _ mq)]].
   + eapply ArithmeticFactTransport.transport;[|exact sx];split;[apply symmetry,arithmetic,addition_zero|split;[apply eq_reflexivity|exact tt]].
   + eapply ArithmeticFactTransport.transport;[|exact form];split;[apply symmetry,arithmetic,addition_zero|repeat first[split|apply eq_reflexivity|exact tt]].
   + eapply ArithmeticFactTransport.transport;[|exact nx];split;[apply symmetry,arithmetic,addition_zero|split;[apply eq_reflexivity|exact tt]].
Defined.
Definition state G q seed g top n D X
 (mq:derives G (ArithmeticTypingOffsetSetup.conditions q)) (fund:derives G (L.room q seed g))
 (head:derives G (Le X seed)) (rise:derives G (Le (Succ g) top)) (look:derives G (L.state q seed g n D))
 (nf:derives G (norm q n X)):derives G (And (L.state q seed (Succ g) (Succ n) (ext D X))
 (L.state q seed top (Add n one) (ext D X))).
Proof.
 pose proof (L.extend G q seed g n D X mq fund look head (ArithmeticTypingOffsetCarrier.normal_subject G q n X mq nf)) as child.
 apply and_intro;[exact child|].
 pose proof (eq_subst G (Succ n) (Add n one) (L.state (Q.rename_parameters S q) (rn seed) (rn top) (Var 0) (rn (ext D X)))) as move.
 unfold inst in move;rewrite !L.state_sub,!Q.parameters_inst,!instantiate_shift_term in move.
 apply move;[apply symmetry,ArithmeticFusedCapturedCompactImage.plus_one|exact (ArithmeticFusedPrepaidBudget.promote_to _ _ _ _ _ _ _ rise child)].
Defined.
End ArithmeticFusedIndexedLiftWorld.
Print Assumptions ArithmeticFusedIndexedLiftWorld.select.
Print Assumptions ArithmeticFusedIndexedLiftWorld.state.
