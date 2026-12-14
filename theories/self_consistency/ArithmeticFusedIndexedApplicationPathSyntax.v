(** Bounded five-code vertex property for a genuine application path. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax
 ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallSyntax ArithmeticFusedIndexedApplicationVertex ArithmeticFusedIndexedApplicationSquare
 ArithmeticFusedJointPathLambda ArithmeticFusedJointPathTransport ArithmeticFusedPathAnnotation ArithmeticFusedScopedPaths ArithmeticFusedGradedPaths
 ArithmeticFusedGradedLookup ArithmeticFusedFutureGuardedWorld ArithmeticFusedVertexInduction ArithmeticFusedInsertionPaths ArithmeticTypingOffsetParameters
 ArithmeticSubstitutionModelRecovery ArithmeticScopeModelRecovery ArithmeticScopeCarrier ArithmeticTermTowerBounds
 ArithmeticFusedIndexedApplicationSubstitution ArithmeticFusedIndexedProductPath ArithmeticHeadPathProgram ArithmeticStandardProgram.
Module ArithmeticFusedIndexedApplicationPathSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation rn:=rename_term. Local Abbreviation sb:=subst_term. Local Abbreviation app:=(binary TApp).
Local Abbreviation core p:=(ArithmeticFusedFutureGuardedWorld.core (ArithmeticFusedJointPathLambda.world (ArithmeticFusedIndexedApplicationVertex.joint p))).
Local Abbreviation cap p:=(ArithmeticTypingOffsetParameters.offset_bound (core p)).
Local Abbreviation ren:=ArithmeticFusedIndexedApplicationVertex.ren. Local Abbreviation sub:=ArithmeticFusedIndexedApplicationVertex.sub.
Definition lift n:=ren (fun i=>n+i).
Lemma lift_ren n p f:ren (ArithmeticClauseRenaming.lift_many n f) (lift n p)=lift n (ren f p).
Proof. destruct p;unfold lift,ren,ArithmeticFusedIndexedApplicationVertex.map;cbn [ArithmeticFusedIndexedApplicationVertex.joint ArithmeticFusedIndexedApplicationVertex.cost ArithmeticFusedIndexedApplicationVertex.number ArithmeticFusedIndexedApplicationVertex.sort_b ArithmeticFusedIndexedApplicationVertex.index_b ArithmeticFusedIndexedApplicationVertex.index_a ArithmeticFusedIndexedApplicationVertex.head_node ArithmeticFusedIndexedApplicationVertex.arg_node ArithmeticFusedIndexedApplicationVertex.class_node ArithmeticFusedIndexedApplicationVertex.small_table ArithmeticFusedIndexedApplicationVertex.heads ArithmeticFusedIndexedApplicationVertex.standard ArithmeticFusedIndexedApplicationVertex.size];f_equal;first [apply ArithmeticFusedJointPathTransport.lift_ren|apply ArithmeticBoundedClauseSyntax.up_rename]. Qed.
Lemma lift_sub n p f:sub (ArithmeticGroundHornSyntax.lifts n f) (lift n p)=lift n (sub f p).
Proof. destruct p;unfold lift,ren,sub,ArithmeticFusedIndexedApplicationVertex.map;cbn [ArithmeticFusedIndexedApplicationVertex.joint ArithmeticFusedIndexedApplicationVertex.cost ArithmeticFusedIndexedApplicationVertex.number ArithmeticFusedIndexedApplicationVertex.sort_b ArithmeticFusedIndexedApplicationVertex.index_b ArithmeticFusedIndexedApplicationVertex.index_a ArithmeticFusedIndexedApplicationVertex.head_node ArithmeticFusedIndexedApplicationVertex.arg_node ArithmeticFusedIndexedApplicationVertex.class_node ArithmeticFusedIndexedApplicationVertex.small_table ArithmeticFusedIndexedApplicationVertex.heads ArithmeticFusedIndexedApplicationVertex.standard ArithmeticFusedIndexedApplicationVertex.size];f_equal;first [apply ArithmeticFusedJointPathTransport.lift_sub|apply ArithmeticGroundHornSyntax.lifted_up]. Qed.
Lemma assigned n p f:sub (ArithmeticLocalAssignments.assign n f) (lift n p)=p.
Proof. destruct p;unfold lift,ren,sub,ArithmeticFusedIndexedApplicationVertex.map;cbn [ArithmeticFusedIndexedApplicationVertex.joint ArithmeticFusedIndexedApplicationVertex.cost ArithmeticFusedIndexedApplicationVertex.number ArithmeticFusedIndexedApplicationVertex.sort_b ArithmeticFusedIndexedApplicationVertex.index_b ArithmeticFusedIndexedApplicationVertex.index_a ArithmeticFusedIndexedApplicationVertex.head_node ArithmeticFusedIndexedApplicationVertex.arg_node ArithmeticFusedIndexedApplicationVertex.class_node ArithmeticFusedIndexedApplicationVertex.small_table ArithmeticFusedIndexedApplicationVertex.heads ArithmeticFusedIndexedApplicationVertex.standard ArithmeticFusedIndexedApplicationVertex.size];f_equal;first [apply ArithmeticFusedJointPathTransport.assigned|apply ArithmeticLocalAssignments.assign_up]. Qed.
Local Abbreviation vertex:=ArithmeticFusedIndexedApplicationVertex.vertex.
Lemma vertex_ren p l n D f u A B V s h:rename_formula h (vertex p l n D f u A B V s)=
 vertex (ren h p) (rn h l) (rn h n) (rn h D) (rn h f) (rn h u) (rn h A) (rn h B) (rn h V) (rn h s).
Proof. unfold vertex,ArithmeticFusedIndexedApplicationVertex.terms;cbn [rename_formula];rewrite ArithmeticFusedJointPathLambda.vertex_ren,
 !ArithmeticFusedGradedPaths.path_ren,!ArithmeticFusedScopedPaths.node_ren,!ArithmeticFusedPathAnnotation.state_ren,
 ArithmeticFusedIndexedApplicationSquare.state_ren,!ArithmeticArgumentPruning.unary_rename,!ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma vertex_sub p l n D f u A B V s h:subst_formula h (vertex p l n D f u A B V s)=
 vertex (sub h p) (sb h l) (sb h n) (sb h D) (sb h f) (sb h u) (sb h A) (sb h B) (sb h V) (sb h s).
Proof. unfold vertex,ArithmeticFusedIndexedApplicationVertex.terms;cbn [subst_formula];rewrite ArithmeticFusedJointPathTransport.vertex_sub,
 !ArithmeticFusedGradedPaths.path_sub,!ArithmeticFusedScopedPaths.node_sub,!ArithmeticFusedPathAnnotation.state_sub,
 ArithmeticFusedIndexedApplicationSquare.state_sub;unfold binary,unary,atom;rewrite !ArithmeticCallSyntax.pair_subst,!ArithmeticCallSyntax.numeral_subst;reflexivity. Qed.
Lemma resources_ren p f:rename_formula f (ArithmeticFusedIndexedApplicationVertex.resources p)=ArithmeticFusedIndexedApplicationVertex.resources (ren f p).
Proof. unfold ArithmeticFusedIndexedApplicationVertex.resources,ArithmeticFusedIndexedApplicationSquare.room,
 ArithmeticFusedIndexedApplicationSubstitution.scope_size;cbn [rename_formula];rewrite ArithmeticFusedIndexedProductPath.inputs_ren,
 !ArithmeticSubstitutionModelRecovery.size_rename,!ArithmeticScopeModelRecovery.capacity_rename,ArithmeticScopeCarrier.scope_limit_rename,
 !ArithmeticTermTowerBounds.iterate_rename,!ArithmeticFusedIndexedApplicationSquare.width_ren,model_rename,ArithmeticHeadPathProgram.model_rename,
 ArithmeticStandardProgram.model_rename;cbn [rename_term];rewrite !ArithmeticSubstitutionModelRecovery.size_rename;reflexivity. Qed.
Definition point p l n D y V f u A B s:=And (Eq y (app f u)) (vertex p l n D f u A B V s).
Definition value p l n D y V:=exists_block 5 (cap p)
 (point (lift 5 p) (up 5 l) (up 5 n) (up 5 D) (up 5 y) (up 5 V) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma point_ren p l n D y V f u A B s h:rename_formula h (point p l n D y V f u A B s)=
 point (ren h p) (rn h l) (rn h n) (rn h D) (rn h y) (rn h V) (rn h f) (rn h u) (rn h A) (rn h B) (rn h s).
Proof. unfold point;cbn [rename_formula];rewrite vertex_ren,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma point_sub p l n D y V f u A B s h:subst_formula h (point p l n D y V f u A B s)=
 point (sub h p) (sb h l) (sb h n) (sb h D) (sb h y) (sb h V) (sb h f) (sb h u) (sb h A) (sb h B) (sb h s).
Proof. unfold point;cbn [subst_formula];rewrite vertex_sub;unfold binary,atom;rewrite ?ArithmeticCallSyntax.pair_subst,?ArithmeticCallSyntax.numeral_subst;reflexivity. Qed.
Lemma value_ren p l n D t B f:rename_formula f (value p l n D t B)=value (ren f p) (rn f l) (rn f n) (rn f D) (rn f t) (rn f B).
Proof. unfold value;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_ren,lift_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma value_sub p l n D t B f:subst_formula f (value p l n D t B)=value (sub f p) (sb f l) (sb f n) (sb f D) (sb f t) (sb f B).
Proof. unfold value;rewrite ArithmeticGroundHornSyntax.block_subst,point_sub,lift_sub,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Definition package G p l n D y V f u A B s (bf:derives G (Le f (cap p))) (bu:derives G (Le u (cap p)))
 (ba:derives G (Le A (cap p))) (bb:derives G (Le B (cap p))) (br:derives G (Le s (cap p))) (v:derives G (point p l n D y V f u A B s)):
 derives G (value p l n D y V).
Proof. unfold value;eapply (ArithmeticWitnessAssignments.witnesses _ 5 _ _ (fun i=>match i with 0=>s|1=>B|2=>A|3=>u|_=>f end));
 [intros [|[|[|[|[|i]]]]] hi;try lia;assumption|]. rewrite point_sub,assigned,!ArithmeticLocalAssignments.assign_up;exact v. Defined.
Definition motive p base l n D y V:=And (Eq n (Add base l)) (value p l n D y V).
Lemma motive_bounded p base l n D y V:bounded (motive p base l n D y V).
Proof. apply bounded_and;[constructor|apply exists_bounded];unfold point,vertex,ArithmeticFusedIndexedApplicationVertex.terms,
 ArithmeticFusedJointPathLambda.vertex,ArithmeticFusedJointPathLambda.body.
 repeat first [apply ArithmeticFusedPathAnnotation.state_bounded|apply ArithmeticFusedGradedPaths.path_bounded|apply ArithmeticFusedGradedLookup.state_bounded|
 apply ArithmeticFusedIndexedApplicationSquare.state_bounded|apply bounded_and|apply bounded_eq]. Qed.
Lemma motive_ren p base l n D y V f:rename_formula f (motive p base l n D y V)=
 motive (ren f p) (rn f base) (rn f l) (rn f n) (rn f D) (rn f y) (rn f V).
Proof. unfold motive;cbn [rename_formula];rewrite value_ren;reflexivity. Qed.
Lemma motive_sub p base l n D y V f:subst_formula f (motive p base l n D y V)=
 motive (sub f p) (sb f base) (sb f l) (sb f n) (sb f D) (sb f y) (sb f V).
Proof. unfold motive;cbn [subst_formula];rewrite value_sub;reflexivity. Qed.
Definition matrix p base:=motive (lift 5 p) (up 5 base) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0).
Lemma matrix_ren p base f l n D t V:ArithmeticFusedVertexInduction.value (matrix p base) (fun i=>Var (f i)) l n D t V=
 motive (ren f p) (rn f base) l n D t V.
Proof. rewrite ArithmeticFusedVertexInduction.eval_renaming;unfold matrix;rewrite motive_ren,lift_ren,!ArithmeticBoundedClauseSyntax.up_rename,
 motive_sub,assigned,!ArithmeticLocalAssignments.assign_up;reflexivity. Qed.
Lemma matrix_init p base l n D t V:ArithmeticFusedVertexInduction.value (matrix p base) Var l n D t V=motive p base l n D t V.
Proof. rewrite ArithmeticFusedVertexInduction.eval_initial;unfold matrix;rewrite motive_sub,assigned,!ArithmeticLocalAssignments.assign_up;reflexivity. Qed.
End ArithmeticFusedIndexedApplicationPathSyntax.
