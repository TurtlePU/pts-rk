(** A literal insertion at cutoff zero below the physical source frame.
    The selected table, extended context, and its typing are constructed
    before any older captured slot spends its binder credit. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticOrderDeductions ArithmeticAdditionCancellation
 ArithmeticSuccessorDeductions ArithmeticDigitBounds ArithmeticDiscreteOrder ArithmeticFactTransport ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticNormalizedFacts ArithmeticFiniteSetActions ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticTypedOffsetPrefix ArithmeticTypedOffsetPrefixRebase
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetModels ArithmeticTypingOffsetSetup ArithmeticTypingOffsetReamount
 ArithmeticTypingOffsetInsertion ArithmeticOffsetContextData ArithmeticFixedOriginInterpretation ArithmeticAuxiliaryTypingConstructors
 ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticWorkerSourceScope
 ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureWindow ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureGuardedCompletion
 ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedWorld ArithmeticFusedFutureGuardedPrefixes ArithmeticFusedFutureGuardedLeaves
 ArithmeticFusedMemoryActivation ArithmeticFusedCapturedReturnFrame ArithmeticFusedReentryCarrier ArithmeticFusedCapturedNumerics
 ArithmeticFusedGradedFunding ArithmeticFusedTerminalProductSorts ArithmeticFusedTerminalNormalArgument ArithmeticFusedTerminalDiagonal
 ArithmeticWorkerConstructionSetup ArithmeticFusedZeroBinderPrice ArithmeticFusedZeroSelection ArithmeticTermTowerBounds.
Module ArithmeticFusedPrepaidBinderWorld.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Module R:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module S0:=ArithmeticFusedTerminalProductSorts.ArithmeticFusedTerminalProductSorts.
Local Abbreviation one:=(Succ Zero). Local Abbreviation s0:=(unary TSort (nc 0)).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation fact:=ArithmeticCheckerFacts.fact.
Local Abbreviation wf:=ArithmeticNormalizedProgram.Wf.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation ctx P n D:=(fact (Q.scope_table P) (Succ (Q.scope_bound P)) Context [n;D]).
Local Abbreviation pref:=ArithmeticTypedOffsetPrefix.state.
Local Abbreviation limit P:=(ArithmeticFiniteSetActions.capacity (Succ (Q.context_bound P))).
Local Abbreviation seed:=ArithmeticFixedOriginInterpretation.seed.
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation X:=ArithmeticFusedCapturedNumerics.carrier.
Local Abbreviation world s v e:=(W.Parameters (target s) (target_depth v) (Succ e) (W.price (ArithmeticFusedFutureGuardedFrame.worlds s v))).
Local Ltac field h:=first[exact h|exact (and_left _ _ _ h)|let t:=constr:(and_right _ _ _ h) in field t].
Definition heads n D A:=ArithmeticFusedZeroSelection.sum [ext D A;one;
 ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [n;D;s0;s0];invoke Scope [A;A]].
Lemma heads_sub n D A f:subst_term f (heads n D A)=heads (subst_term f n) (subst_term f D) (subst_term f A).
Proof. unfold heads,ArithmeticFusedZeroSelection.sum,ArithmeticNormalizedProgram.query;cbn [fold_right subst_term];rewrite !ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Lemma height:ArithmeticTermTowerBounds.height (heads (Var 0) (Var 1) (Var 2))<=1706.
Proof. vm_compute;lia. Qed.
Definition paid G s n D A (bn:derives G (Le n (X s))) (bd:derives G (Le D (X s))) (ba:derives G (Le A (X s))):
 derives G (Le (heads n D A) (Q.src_bound (target s))).
Proof.
 pose (f:=fun i=>match i with 0=>n|1=>D|_=>A end).
 assert (bounds:forall i,derives G (Le (f i) (X s))) by (intros [|[|i]];assumption).
 pose proof (ArithmeticTermTowerBounds.expression_bound (heads (Var 0) (Var 1) (Var 2)) G f (X s) bounds) as price.
 rewrite heads_sub in price;eapply transitive;[exact price|].
 eapply transitive;[apply ArithmeticTermTowerBounds.height_monotone;exact height|exact (ArithmeticFusedGradedFunding.source_credit G s)].
Defined.
Definition selected (P:W.parameters) n D A:=ArithmeticBoundedQuantifierBlocks.exists_block 1 (limit (W.core P))
 (W.world (W.ren S P) one (Var 0) (shift_term n) (shift_term D) Zero (ext (shift_term D) (shift_term A))).
Definition at_table G (P:W.parameters) n D A I
 (ready:derives G (ArithmeticFusedFutureGuardedPrefixes.ready P n D)) (active:derives G (Le one (W.reach P)))
 (table:derives G (ArithmeticTypingOffsetSetup.conditions (ArithmeticTypingOffsetReamount.at_amount (W.core P) one I)))
 (bi:derives G (Le I (limit (W.core P)))) (small:derives G (Le (ext D A) (seed (W.core P))))
 (prefix:derives G (pref (W.core P) n D one (ext D A))):
 derives G (W.world P one I n D Zero (ext D A)).
Proof.
 apply and_intro;[eapply W.enter;[field ready|apply eq_reflexivity|exact active|field ready|exact small]|].
 apply and_intro;[exact (ArithmeticTypingOffsetSetup.insertion_model _ _ table)|apply and_intro;[eapply transitive;[exact active|field ready]|]].
 apply and_intro;[exact bi|apply and_intro;[|field prefix]].
 eapply (ArithmeticTypedOffsetPrefix.realize _ (ArithmeticTypingOffsetReamount.at_amount (W.core P) one I));[exact table|field ready|exact prefix|exact small].
Defined.
Definition choose G (P:W.parameters) n D A (ready:derives G (ArithmeticFusedFutureGuardedPrefixes.ready P n D))
 (active:derives G (Le one (W.reach P))) (small:derives G (Le (ext D A) (seed (W.core P))))
 (prefix:derives G (pref (W.core P) n D one (ext D A))):derives G (selected P n D A).
Proof.
 pose proof (renaming _ _ S ready) as rr;rewrite ArithmeticFusedFutureGuardedPrefixes.ready_ren in rr.
 pose proof (renaming _ _ S prefix) as pp;rewrite ArithmeticTypedOffsetPrefix.state_rename in pp.
 pose proof (renaming _ _ S small) as ss;cbn [rename_formula] in ss;rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticFixedOriginInterpretation.seed_rename in ss.
 unfold selected;eapply (ArithmeticBoundedBlockMapping.map_block 1);[|exact (ArithmeticTypingOffsetReamount.construct G (W.core P) one ltac:(field ready) (transitive _ _ _ _ active ltac:(field ready)))].
 eapply at_table;[do 2 apply under;exact rr|do 2 apply under;exact (renaming _ _ S active)|apply here|
   apply under,here|do 2 apply under;exact ss|do 2 apply under;exact pp].
Defined.
Section Physical.
Context (G:list formula) (s:setup) (v:frame) (w Z e:term) (r:R.ready G s v w Z)
 (horizon:derives G (Le (Succ e) (remaining v))).
Let n:=depth v. Let D:=context v. Let P:=target s.
Let st:=R.facts r R.Started.
Let m:=ArithmeticFusedFutureWindow.prefix G s v st.
Let ready0:=ArithmeticFusedFutureGuardedCompletion.ready G s v (R.price_eq r) (R.bound_eq r) st.
Let hi:=ArithmeticFusedMemoryActivation.wellformed G s v st.
Let orig:=ArithmeticTypingOffsetSetup.source_original _ _ m.
Let big:=ArithmeticTypingOffsetModels.source_target_bound _ _ m.
Let aux:=ArithmeticTypingOffsetSetup.original_auxiliary_capacity _ _ m.
Let bn:derives G (Le n (X s)):=transitive _ _ _ _ (S0.depth_bound G s v w Z r) (ArithmeticFusedGradedFunding.bound_in G s).
Let bd:derives G (Le D (X s)):=transitive _ _ _ _ (ArithmeticFusedCapturedReturnFrame.physical _ _ _ st) (ArithmeticFusedReentryCarrier.data _ _ _ _ _ _).
Local Ltac pay h:=eapply transitive;[|exact h];unfold heads;ArithmeticFusedZeroSelection.pick.
Let active:derives G (Le one (Succ e)):=ArithmeticSuccessorDeductions.successor_monotone _ _ _ (zero _ _).
Let ctx0:=ArithmeticFusedFutureGuardedLeaves.context_scope G s v st.
Definition declaration A a av (ba:derives G (Le A (X s)))
 (scope:derives G (fact (Q.src_original P) (Succ (Q.src_bound P)) Scope [n;A]))
 (formed:derives G (ty (interpretation s) n D A (unary TSort a)))
 (nf:derives G (ArithmeticNormalizedFacts.fact (Q.out_aux P) (Succ (Q.out_aux_bound P)) ArithmeticNormalizedProgram.Normal [n;A]))
 (gr:derives G (fact (Q.out_original P) (Succ (Q.out_bound P)) Natural [a;av])):
 derives G (selected (world s v e) n D A).
Proof.
 pose proof (paid G s n D A bn bd ba) as bp.
 assert (small:derives G (Le (ext D A) (seed P))) by (eapply transitive;[pay bp|eapply transitive;[exact (ArithmeticTypingOffsetModels.source_scope_bound _ _ m)|apply ArithmeticAdditionCancellation.extend_right]]).
 eapply choose;[|exact active|exact small|].
 - apply and_intro;[exact m|apply and_intro;[eapply transitive;[exact horizon|field ready0]|]].
   apply and_intro;[field ready0|apply and_intro;field ready0].
 - eapply (ArithmeticTypedOffsetPrefix.extension _ P n D Zero D A a av (Q.src_bound P) (Q.src_original P));
   [exact m|eapply transitive;[pay bp|exact (ArithmeticTypingOffsetModels.source_input_bound _ _ m)]|exact ctx0|
    exact (ArithmeticTypedOffsetPrefixRebase.initial G P n D m ctx0 hi)|exact orig|
    exact (ArithmeticTypingOffsetModels.source_context_bound _ _ m)| | | |exact gr|exact small].
   all:eapply ArithmeticFactTransport.transport;[|first[exact scope|exact formed|exact nf]];
     split;[apply symmetry,arithmetic,addition_zero|repeat first[split|apply eq_reflexivity|exact tt]].
Defined.
Definition compact A a av (nf:derives G (ArithmeticHereditaryNormalSyntax.normal (K s) n A))
 (formed:derives G (ty (interpretation s) n D A (unary TSort a)))
 (gr:derives G (fact (Q.out_original P) (Succ (Q.out_bound P)) Natural [a;av])):
 derives G (selected (world s v e) n D A).
Proof.
 pose proof (ArithmeticFusedTerminalDiagonal.compact_model G s v w Z r) as mk.
 pose proof (transitive _ _ _ _ (ArithmeticFusedCapturedNumerics.normal_base G s) (ArithmeticFusedCapturedNumerics.base_carrier G s)) as nb.
 pose proof (transitive _ _ _ _ (ArithmeticFusedCapturedNumerics.syntax_base G s) (ArithmeticFusedCapturedNumerics.base_carrier G s)) as sb.
 assert (ba:derives G (Le A (X s))) by (eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [n;A] 1 nf)|exact nb]).
 eapply declaration;[exact ba| |exact formed|eapply ArithmeticTypingOffsetInsertion.auxiliary_fact;[exact m|exact (ArithmeticFusedTerminalNormalArgument.normal G s n A mk m nf)]|exact gr].
 eapply (ArithmeticWorkerSourceScope.from_normal _ (K s));[exact mk|exact orig| | |exact nf].
 - pose proof (ArithmeticFusedTerminalNormalArgument.paid G s _ _ sb nb) as bp;eapply transitive;[|exact bp];unfold ArithmeticFusedTerminalNormalArgument.heads;ArithmeticFusedZeroSelection.pick.
 - pose proof (paid G s n D _ bn bd nb) as bp;pay bp.
Defined.
Definition universe:derives G (selected (world s v e) n D s0).
Proof.
 assert (run:derives G (Le one (duration s))) by (eapply transitive;[exact active|];eapply transitive;[exact horizon|];eapply transitive;[apply ArithmeticDigitBounds.extend_left|field st]).
 pose proof (transitive _ _ _ _ (S0.sort_price G s v w Z r) (ArithmeticFusedGradedFunding.small_in G s v w Z r)) as bs.
 pose proof (paid _ s n D s0 bn bd bs) as bp.
 pose proof (ArithmeticTypingOffsetModels.old_fact _ _ _ _ m (S0.zero_grade G s v w Z r run)) as grade.
 eapply (declaration s0 (nc 0) Zero);[exact bs|exact (S0.sort_scope G s v w Z r run)| | |exact grade].
 - eapply (ArithmeticAuxiliaryTypingConstructors.sort _ _ _ _ _ _ _ _ Zero);[exact (ArithmeticTypingOffsetSetup.target_auxiliary _ _ m)|exact aux|exact hi|exact grade|].
   eapply transitive;[pay bp|eapply transitive;[exact big|exact aux]].
 - eapply ArithmeticTypingOffsetInsertion.auxiliary_fact;[exact m|exact (S0.normal G s v w Z r run)].
Defined.
End Physical.
End ArithmeticFusedPrepaidBinderWorld.
Print Assumptions ArithmeticFusedPrepaidBinderWorld.compact.
Print Assumptions ArithmeticFusedPrepaidBinderWorld.universe.
