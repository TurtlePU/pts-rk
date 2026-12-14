(** Fixed source and destination worlds for a single edge under weakening.
    All recursion refers to these same finite checkers. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticFactTransport ArithmeticStructuralCallBounds ArithmeticBinaryConstructors ArithmeticModelCarrier ArithmeticShiftEnvelopes ArithmeticShiftOutputSyntax ArithmeticShiftTotality ArithmeticShiftNodeView ArithmeticShiftFunctionality ArithmeticScopeViews ArithmeticSuperdevelopment ArithmeticWorkerBodyParallelProgram ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionCases ArithmeticSuperdevelopmentSubstitutionShiftSyntax ArithmeticSuperdevelopmentSubstitutionScope ArithmeticSuperdevelopmentSubstitutionShiftCapacity ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticSuperdevelopmentSubstitutionShiftModels.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionCases.ArithmeticSuperdevelopmentSubstitutionCases ArithmeticSuperdevelopmentSubstitutionShiftSyntax.ArithmeticSuperdevelopmentSubstitutionShiftSyntax.
Local Abbreviation check:=ArithmeticCheckerFacts.model.
Local Abbreviation graph:=ArithmeticSuperdevelopment.model.
Local Abbreviation query:=ArithmeticWorkerBodyParallelProgram.query.
Definition ceiling C:=query (Succ C) C C.
Lemma ceiling_rename C f:rename_term f (ceiling C)=ceiling (rename_term f C).
Proof. unfold ceiling,ArithmeticWorkerBodyParallelProgram.query;rewrite ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Record settings G (p:nat->term):Type:=Ready {
 width:p 3=Succ (p 12); source_graph:derives G (checked p);
 external_model:derives G (check (p 12) (p 2) (p 3)); scope_model:derives G (check (p 4) (p 5) (Succ (p 4)));
 shift_model:derives G (check (p 6) (p 7) (Succ (p 6)));raw_model:derives G (check (p 8) (p 9) (Succ (p 8)));
 target_graph:derives G (graph (p 10) (p 9) (Succ (p 8)) (p 11));
 scope_room:derives G (Le (ArithmeticSuperdevelopmentSubstitutionScope.limit (p 0) (p 12)) (p 4));
 shift_room:derives G (Le (ArithmeticShiftEnvelopes.limit (p 4)) (p 6));raw_room:derives G (Le (ArithmeticSuperdevelopmentSubstitutionShiftCapacity.limit (p 6)) (p 8));
 graph_room:derives G (Le (ceiling (p 6)) (p 10));
 source_to_shift:derives G (Le (p 0) (p 6)); external_to_shift:derives G (Le (p 12) (p 6)); scope_to_shift:derives G (Le (p 4) (p 6))}.
Arguments source_graph {G p} _.
Arguments scope_model {G p} _.
Arguments shift_model {G p} _.
Arguments raw_model {G p} _.
Arguments raw_room {G p} _.
Arguments target_graph {G p} _.
Definition lift G p K f (m:ArithmeticFusedZeroFrameWitnesses.move G K f) q (e:forall i,q i=rename_term f (p i)) (F:settings G p):settings K q.
Proof.
 destruct F as [w g o sc0 sh raw0 tar sr hr rr gr a b c];constructor;repeat rewrite e.
 - rewrite w;reflexivity.
 - pose proof (m _ g) as E;rewrite checked_rename in E;unfold checked;repeat rewrite e;exact E.
 - pose proof (m _ o) as E;rewrite model_rename in E;exact E.
 - pose proof (m _ sc0) as E;rewrite model_rename in E;exact E.
 - pose proof (m _ sh) as E;rewrite model_rename in E;exact E.
 - pose proof (m _ raw0) as E;rewrite model_rename in E;exact E.
 - pose proof (m _ tar) as E;rewrite ArithmeticSuperdevelopment.model_rename in E;exact E.
 - pose proof (m _ sr) as E;cbn [rename_formula] in E;rewrite ArithmeticSuperdevelopmentSubstitutionScope.limit_rename in E;exact E.
 - pose proof (m _ hr) as E;cbn [rename_formula] in E;rewrite ArithmeticShiftEnvelopes.limit_rename in E;exact E.
 - pose proof (m _ rr) as E;cbn [rename_formula] in E;rewrite ArithmeticSuperdevelopmentSubstitutionShiftCapacity.limit_rename in E;exact E.
 - pose proof (m _ gr) as E;cbn [rename_formula] in E;rewrite ceiling_rename in E;exact E.
 - exact (m _ a).
 - exact (m _ b).
 - exact (m _ c).
Defined.
Definition post G p n t u (F:settings G p) (A:derives G (observed p n t u)) (S:derives G (sc p n t)):derives G (sc p n u).
Proof. destruct F as [w g o c h x y l];unfold checked in g;rewrite w in g,o.
 exact (ArithmeticSuperdevelopmentSubstitutionScope.original_scope G (p 0) (p 1) (p 12) (p 2) (p 4) (p 5) n t u g o c l A S). Defined.
Definition choose G p n k t Z (F:settings G p) (I:derives G (Le k n)) (S0:derives G (sc p n t))
 (go:forall K f,ArithmeticFusedZeroFrameWitnesses.move G K f->forall x,derives K (slide (ren f p) (rename_term f k) (rename_term f t) x)->derives K (rename_formula f Z)):derives G Z.
Proof.
 pose proof (ArithmeticShiftTotality.shift_total G (p 4) (p 5) (p 6) (p 7) n k t (scope_model F) (shift_model F) (shift_room _ _ F) I S0) as H.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 1 (Exp (ArithmeticShiftEnvelopes.exponent n t)));[|exact H];unfold ArithmeticQuantifierBlocks.raise;
 eapply (go _ (fun i=>1+i) (ArithmeticFusedZeroFrameWitnesses.raised 1 _ G _) (Var 0));eapply and_right;apply here.
Defined.
Definition node_view G p mode k a b y Z (F:settings G p) (O:derives G (slide p k (binary (tag mode) a b) y))
 (go:forall K f,ArithmeticFusedZeroFrameWitnesses.move G K f->forall x v,
 derives K (Eq (rename_term f y) (binary (tag mode) x v))->derives K (slide (ren f p) (rename_term f k) (rename_term f a) x)->
 derives K (slide (ren f p) (next mode (rename_term f k)) (rename_term f b) v)->derives K (rename_formula f Z)):derives G Z.
Proof.
 pose proof (ArithmeticShiftNodeView.node_view G mode (p 6) (p 7) k a b y (shift_model F) O) as h.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 2 (p 6));[|exact h];unfold ArithmeticQuantifierBlocks.raise;
 eapply (go _ (fun i=>2+i) (ArithmeticFusedZeroFrameWitnesses.raised 2 (p 6) G _) (Var 1) (Var 0));
 [eapply and_left;apply here|eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here].
Defined.
Definition head_bound G p n t u k x y (F:settings G p) (O:derives G (observed p n t u)) (A:derives G (slide p k t x)) (B:derives G (slide p k u y)):derives G (Le (query (Succ n) x y) (p 10)).
Proof.
 eapply transitive;[|exact (graph_room G p F)];eapply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|];cbn [tuple_term].
 eapply ArithmeticStructuralCallBounds.pair_monotone;[apply successor_monotone;eapply transitive;[exact (ArithmeticSuperdevelopmentSubstitutionScope.field G p n t u 0 O)|exact (source_to_shift G p F)]|].
 eapply ArithmeticStructuralCallBounds.pair_monotone;[apply reflects;exact (field_bound G (p 7) (Succ (p 6)) Shift [k;t;x] 2 A)|].
 eapply ArithmeticStructuralCallBounds.pair_monotone;[apply reflects;exact (field_bound G (p 7) (Succ (p 6)) Shift [k;u;y] 2 B)|apply reflexive].
Defined.
End ArithmeticSuperdevelopmentSubstitutionShiftModels.
