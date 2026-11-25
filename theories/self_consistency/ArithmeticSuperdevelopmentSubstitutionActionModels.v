(** Finite witnesses for simultaneous substitution. The small original checker
    recovers scopes by the visible fields, so that newly exposed lambda and
    argument substitutions use the same raw carrier at every recursive call. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticTermTowerBounds ArithmeticTermNodesBounds ArithmeticTermNodesProgram ArithmeticWorkerBodySortSupport ArithmeticWorkerBodySortCodeSyntax ArithmeticWorkerBodySortShift ArithmeticWorkerBodyRankOneResult ArithmeticScopeCarrier ArithmeticScopePolynomialRecovery ArithmeticRawSubstitutionModelSyntax ArithmeticSubstitutionInterchangeModelBounds ArithmeticModelCarrier ArithmeticSuperdevelopment ArithmeticWorkerBodyParallelProgram ArithmeticTypedSourceSuperReplayHeight ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionCases ArithmeticSuperdevelopmentSubstitutionScope ArithmeticSuperdevelopmentSubstitutionArgument ArithmeticSuperdevelopmentSubstitutionShiftSquare ArithmeticSuperdevelopmentSubstitutionShiftModels ArithmeticSuperdevelopmentSubstitutionArgumentAction ArithmeticSuperdevelopmentSubstitutionActionSyntax ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticSuperdevelopmentSubstitutionActionModels.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionCases.ArithmeticSuperdevelopmentSubstitutionCases ArithmeticSuperdevelopmentSubstitutionActionSyntax.ArithmeticSuperdevelopmentSubstitutionActionSyntax.
Local Abbreviation check:=ArithmeticCheckerFacts.model.
Local Abbreviation graph:=ArithmeticSuperdevelopment.model.
Local Abbreviation query:=ArithmeticWorkerBodyParallelProgram.query.
Local Abbreviation scope_capacity t:=(ArithmeticScopePolynomialRecovery.capacity (ArithmeticScopeCarrier.scope_limit t)).
Local Abbreviation fuel:=ArithmeticSuperdevelopmentSubstitutionArgumentAction.fuel.
Local Abbreviation arg:=ArithmeticSuperdevelopmentSubstitutionArgument.entry.
Local Abbreviation edge:=ArithmeticSuperdevelopmentSubstitutionArgumentAction.edge.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Definition local_limit (p:nat->term):=Add (Succ (Succ (p 0))) (fuel p).
Definition ceiling c:=query c c c.
Lemma fuel_rename p f:rename_term f (fuel p)=fuel (ren f p). Proof. unfold fuel;cbn [rename_term];rewrite ArithmeticWorkerBodyRankOneResult.code_rename;reflexivity. Qed.
Lemma local_rename p f:rename_term f (local_limit p)=local_limit (ren f p). Proof. unfold local_limit;cbn [rename_term];rewrite fuel_rename;reflexivity. Qed.
Lemma ceiling_rename c f:rename_term f (ceiling c)=ceiling (rename_term f c). Proof. unfold ceiling,ArithmeticWorkerBodyParallelProgram.query;rewrite ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Definition profile_lift G p K f (m:move G K f) q (e:forall i,q i=rename_term f(p i)) (F:ArithmeticSuperdevelopmentSubstitutionArgument.settings G p):ArithmeticSuperdevelopmentSubstitutionArgument.settings K q.
Proof.
 destruct F as [s a b c d g h];constructor;unfold ArithmeticSuperdevelopmentSubstitutionArgument.ready in *;repeat rewrite e.
 - pose proof (m _ s) as E;rewrite ArithmeticWorkerBodySortCodeSyntax.model_rename in E;exact E.
 - pose proof (m _ a) as E;rewrite model_rename in E;exact E.
 - pose proof (m _ b) as E;cbn [rename_formula] in E;rewrite ArithmeticScopeCarrier.scope_limit_rename in E;exact E.
 - pose proof (m _ c) as E;cbn [rename_formula] in E;rewrite ArithmeticTermNodesBounds.limit_rename in E;exact E.
 - pose proof (m _ d) as E;cbn [rename_formula] in E;unfold ArithmeticTermNodesProgram.query in *;rewrite ArithmeticCallSyntax.invoke_rename in E;exact E.
 - pose proof (m _ g) as E;cbn [rename_formula] in E;unfold ArithmeticWorkerBodySortSupport.query in *;rewrite ArithmeticCallSyntax.invoke_rename in E;exact E.
 - pose proof (m _ h) as E;cbn [rename_formula] in E;unfold ArithmeticWorkerBodySortShift.query,ArithmeticWorkerBodySortSupport.query in *;rewrite ArithmeticCallSyntax.invoke_rename in E;exact E.
Defined.
Definition arguments_lift G p K f (m:move G K f) q (e:forall i,q i=rename_term f(p i)) (F:ArithmeticSuperdevelopmentSubstitutionArgumentAction.settings G p):ArithmeticSuperdevelopmentSubstitutionArgumentAction.settings K q.
Proof.
 destruct F as [a b c d g];constructor.
 - exact (profile_lift G p K f m q e a).
 - eapply ArithmeticSuperdevelopmentSubstitutionShiftModels.lift;[exact m| |exact b].
   intro i;do 12 (destruct i as [|i];[cbn [ArithmeticSuperdevelopmentSubstitutionArgumentAction.shadow];rewrite e;reflexivity|]);cbn [ArithmeticSuperdevelopmentSubstitutionArgumentAction.shadow];rewrite e;reflexivity.
 - pose proof (m _ c) as E;cbn [rename_formula] in E;rewrite ArithmeticTermTowerBounds.iterate_rename,fuel_rename in E;unfold fuel,ren in *;repeat rewrite e;exact E.
 - pose proof (m _ d) as E;cbn [rename_formula] in E;rewrite ArithmeticTermTowerBounds.iterate_rename,fuel_rename in E;unfold fuel,ren in *;repeat rewrite e;exact E.
 - pose proof (m _ g) as E;cbn [rename_formula] in E;rewrite ArithmeticScopePolynomialRecovery.capacity_rename,ArithmeticScopeCarrier.scope_limit_rename,fuel_rename in E;unfold fuel,ren in *;repeat rewrite e;exact E.
Defined.
Record settings G (p:nat->term):Type:=Ready {
 arguments:ArithmeticSuperdevelopmentSubstitutionArgumentAction.settings G p;
 width:p 3=Succ (p 12); source_graph:derives G (checked p);external_model:derives G (check (p 12) (p 2) (p 3));
 target_raw:derives G (check (p 8) (p 9) (Succ (p 8)));target_graph:derives G (graph (p 10) (p 9) (Succ (p 8)) (p 11));
 small:derives G (check (p 18) (p 19) (Succ (p 18)));
 scope_room:derives G (Le (ArithmeticSuperdevelopmentSubstitutionScope.limit (p 0) (p 12)) (p 4));
 seed_room:derives G (Le (p 13) (p 6));external_to_raw:derives G (Le (p 12) (p 6));
 small_scope:derives G (Le (scope_capacity (local_limit p)) (p 18)); small_raw:derives G (Le (ArithmeticRawSubstitutionModelSyntax.target (p 18)) (p 6)); small_to_raw:derives G (Le (p 18) (p 6));
 interchange:derives G (Le (ArithmeticSubstitutionInterchangeModelBounds.output (p 6)) (p 8));graph_room:derives G (Le (ceiling (p 6)) (p 10));
 argument_super:derives G (Le (ArithmeticTermTowerBounds.iterate 299 (fuel p)) (p 10));argument_raw:derives G (Le (ArithmeticTermTowerBounds.iterate 232 (fuel p)) (p 8))}.
Arguments arguments {G p} _.
Arguments target_graph {G p} _.
Arguments seed_room {G p} _.
Definition lift G p K f (m:move G K f) q (e:forall i,q i=rename_term f(p i)) (F:settings G p):settings K q.
Proof.
 destruct F as [a w g o t v s sr sd er sc r j i h ag ar];constructor;repeat rewrite e.
 - exact (arguments_lift G p K f m q e a).
 - rewrite w;reflexivity.
 - pose proof (m _ g) as E;rewrite checked_rename in E;unfold checked;repeat rewrite e;exact E.
 - pose proof (m _ o) as E;rewrite model_rename in E;exact E.
 - pose proof (m _ t) as E;rewrite model_rename in E;exact E.
 - pose proof (m _ v) as E;rewrite ArithmeticSuperdevelopment.model_rename in E;exact E.
 - pose proof (m _ s) as E;rewrite model_rename in E;exact E.
 - pose proof (m _ sr) as E;cbn [rename_formula] in E;rewrite ArithmeticSuperdevelopmentSubstitutionScope.limit_rename in E;exact E.
 - exact (m _ sd).
 - exact (m _ er).
 - pose proof (m _ sc) as E;cbn [rename_formula] in E;rewrite ArithmeticScopePolynomialRecovery.capacity_rename,ArithmeticScopeCarrier.scope_limit_rename,local_rename in E;unfold local_limit,fuel,ren in *;repeat rewrite e;exact E.
 - pose proof (m _ r) as E;cbn [rename_formula] in E;rewrite ArithmeticRawSubstitutionModelSyntax.target_rename in E;exact E.
 - exact (m _ j).
 - pose proof (m _ i) as E;cbn [rename_formula] in E;rewrite ArithmeticSubstitutionInterchangeModelBounds.output_rename in E;exact E.
 - pose proof (m _ h) as E;cbn [rename_formula] in E;rewrite ceiling_rename in E;exact E.
 - pose proof (m _ ag) as E;cbn [rename_formula] in E;rewrite ArithmeticTermTowerBounds.iterate_rename,fuel_rename in E;unfold fuel,ren in *;repeat rewrite e;exact E.
 - pose proof (m _ ar) as E;cbn [rename_formula] in E;rewrite ArithmeticTermTowerBounds.iterate_rename,fuel_rename in E;unfold fuel,ren in *;repeat rewrite e;exact E.
Defined.
Definition scope_model G p (F:settings G p):derives G (check (p 4) (p 5) (Succ (p 4))):=and_left _ _ _ (ArithmeticSuperdevelopmentSubstitutionArgument.models (ArithmeticSuperdevelopmentSubstitutionArgumentAction.profile (arguments F))).
Definition raw_model G p (F:settings G p):derives G (check (p 6) (p 7) (Succ (p 6))):=ArithmeticSuperdevelopmentSubstitutionArgument.raw G p (ArithmeticSuperdevelopmentSubstitutionArgumentAction.profile (arguments F)).
Definition inject_argument G p n x y (F:settings G p) (N:derives G (Le n (p 13))) (A:derives G (arg p n x)) (P:derives G (edge p n x y)):derives G (target p n x y).
Proof.
 pose proof (ArithmeticSuperdevelopmentSubstitutionArgumentAction.weakening (arguments F)) as S.
 eapply (ArithmeticTypedSourceSuperReplayHeight.restrict G (p 20) (p 22) (p 23) (p 21) (p 10) (p 8) (p 9) (p 11) (p 4) (p 5) (fuel p) n x y).
 - exact (ArithmeticSuperdevelopmentSubstitutionShiftModels.raw_model S).
 - exact (ArithmeticSuperdevelopmentSubstitutionShiftModels.target_graph S).
 - exact (target_raw G p F).
 - exact (target_graph F).
 - exact (argument_super G p F).
 - exact (argument_raw G p F).
 - exact (scope_model G p F).
 - exact (ArithmeticSuperdevelopmentSubstitutionArgumentAction.bound G p n x (arguments F) N A).
 - exact (and_left _ _ _ A).
 - exact P.
Defined.
Definition head_room G p n a b (F:settings G p) (N:derives G (Le n (p 6))) (A:derives G (Le a (p 6))) (B:derives G (Le b (p 6))):derives G (Le (query n a b) (p 10)).
Proof.
 eapply transitive;[|exact (graph_room G p F)];eapply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|];cbn [tuple_term].
 eapply ArithmeticStructuralCallBounds.pair_monotone;[exact N|];eapply ArithmeticStructuralCallBounds.pair_monotone;[exact A|];eapply ArithmeticStructuralCallBounds.pair_monotone;[exact B|apply reflexive].
Defined.
Definition post G p n t u (F:settings G p) (A:derives G (observed p n t u)) (S:derives G (sc p n t)):derives G (sc p n u).
Proof. pose proof (source_graph G p F) as g;pose proof (external_model G p F) as o;unfold checked in g;rewrite (width G p F) in g,o;exact (ArithmeticSuperdevelopmentSubstitutionScope.original_scope G (p 0) (p 1) (p 12) (p 2) (p 4) (p 5) n t u g o (scope_model G p F) (scope_room G p F) A S). Defined.
Definition compact G p n t (F:settings G p) (N:derives G (Le n (local_limit p))) (T:derives G (Le t (local_limit p))) (S:derives G (sc p n t)):derives G (fact (p 19) (Succ (p 18)) Scope [n;t]).
Proof. exact (ArithmeticScopePolynomialRecovery.from_fields G (p 4) (p 5) (p 18) (p 19) (local_limit p) n t (scope_model G p F) (small G p F) (small_scope G p F) S N T). Defined.
Definition raw_scope G p n t (F:settings G p) (N:derives G (Le n (local_limit p))) (T:derives G (Le t (local_limit p))) (S:derives G (sc p n t)):derives G (fact (p 7) (Succ (p 6)) Scope [n;t]).
Proof. eapply ArithmeticModelCarrier.original_fact;[exact (small_to_raw G p F)|exact (small G p F)|exact (raw_model G p F)|exact (compact G p n t F N T S)]. Defined.
Definition choose G p n k y t Z (F:settings G p) (Y:derives G (fact (p 19) (Succ (p 18)) Scope [n;y])) (T:derives G (fact (p 19) (Succ (p 18)) Scope [Succ n;t])) (I:derives G (Le k n))
 (go:forall K f,move G K f->forall u,derives K (raw (ren f p) (rename_term f k) (rename_term f y) (rename_term f t) u)->derives K (rename_formula f Z)):derives G Z.
Proof. eapply ArithmeticSuperdevelopmentSubstitutionShiftSquare.choose_raw;[exact (small G p F)|exact (raw_model G p F)|exact (small_raw G p F)|exact Y|exact T|exact I|exact go]. Defined.
End ArithmeticSuperdevelopmentSubstitutionActionModels.
Print Assumptions ArithmeticSuperdevelopmentSubstitutionActionModels.choose.
Print Assumptions ArithmeticSuperdevelopmentSubstitutionActionModels.inject_argument.
