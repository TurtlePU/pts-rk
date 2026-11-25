(** A triangle for the actual two finite tables, reduced to the bounded
    simultaneous substitution square at the only contracted-head case. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticWorkerBodyParallelProgram ArithmeticFusedZeroFrameWitnesses ArithmeticSuperdevelopment ArithmeticSuperdevelopmentSubstitutionSquare ArithmeticSuperdevelopmentSquareAt ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionCases ArithmeticSuperdevelopmentSubstitutionRules ArithmeticSuperdevelopmentTriangleSyntax ArithmeticSuperdevelopmentTriangleInputs ArithmeticSuperdevelopmentTriangleBeta ArithmeticSuperdevelopmentTriangleNode ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticParallelPassNodeView ArithmeticParallelPassNodeAgreement.
Module ArithmeticSuperdevelopmentTriangle.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionCases.ArithmeticSuperdevelopmentSubstitutionCases ArithmeticSuperdevelopmentSubstitutionRules.ArithmeticSuperdevelopmentSubstitutionRules ArithmeticSuperdevelopmentTriangleSyntax.ArithmeticSuperdevelopmentTriangleSyntax ArithmeticSuperdevelopmentTriangleInputs.ArithmeticSuperdevelopmentTriangleInputs.
Local Abbreviation pass:=ArithmeticWorkerBodyParallelProgram.pass.
Local Abbreviation query:=ArithmeticWorkerBodyParallelProgram.query.
Local Abbreviation ob:=ArithmeticParallelPassObservation.obs.
Local Abbreviation details:=ArithmeticParallelPassViewSyntax.details.
Definition square (p:nat->term):=ArithmeticSuperdevelopmentSubstitutionSquare.square (p 4) (p 5) (p 2) (p 3) (data_bound p).
Lemma square_rename p f:rename_formula f (square p)=square (ren f p).
Proof. unfold square,data_bound;rewrite ArithmeticSuperdevelopmentSubstitutionSquare.square_rename;reflexivity. Qed.
Lemma square_ext p q (E:forall i,p i=q i):square p=square q.
Proof. unfold square,data_bound,ArithmeticParallelPassViewSyntax.radius,greedy;repeat rewrite E;reflexivity. Qed.
Definition need G p k (s:nat->term):Type:=match k with Beta=>ArithmeticSuperdevelopmentSquareAt.at_source G (p 4) (p 5) (p 2) (p 3) (data_bound p) (s 0) (s 4) (s 5)|_=>unit end.
Definition plain G p k s (S:derives G (square p)):need G p k s.
Proof. destruct k;try exact tt;apply ArithmeticSuperdevelopmentSquareAt.plain;exact S. Defined.
Definition reindex G K f (mv:ArithmeticFusedZeroFrameWitnesses.move G K f) p k s (N:need G p k s):need K (ren f p) k (ren f s).
Proof. destruct k;try exact tt;exact (ArithmeticSuperdevelopmentSquareAt.carry G K f mv _ _ _ _ _ _ _ _ N). Defined.
Local Ltac field H i:=lazymatch i with 0=>eapply and_left;exact H|S ?j=>let V:=constr:(and_right _ _ _ H) in field V j end.
Local Ltac carried m h rule:=let P:=fresh in pose proof (m _ h) as P;rewrite rule in P;exact P.
Definition at_node G p k s v x y (J:k<>Id) (M:derives G (setup p)) (S:need G p k s)
 (B:locals G k s (p 0)) (D:raw G k p s) (I:mapped G triangle k p s)
 (O:derives G (ob (greedy p) (s 0) (input k s) v)) (E:derives G (observed p (s 0) (input k s) (output k s)))
 (K:derives G (details (greedy p) (node k) (s 0) (s 1) (s 2) v x y)):derives G (pass (p 4) (p 5) (s 0) (output k s) v).
Proof.
 pose proof (room _ p _ _ _ _ M E O) as Z.
 pose proof (and_left _ _ _ K) as X;pose proof (and_left _ _ _ (and_right _ _ _ K)) as Y;pose proof (and_right _ _ _ (and_right _ _ _ K)) as T.
 destruct k;[contradiction| | | |]. all: destruct I as [F A];pose proof (use G p _ _ _ _ F X) as HF;pose proof (use G p _ _ _ _ A Y) as HA.
 1-2: eapply ArithmeticSuperdevelopmentTriangleNode.output;[apply symmetry;exact T|].
 1-2: first [eapply (ArithmeticSuperdevelopment.binder _ false)|eapply (ArithmeticSuperdevelopment.binder _ true)];
 [field M 2|exact HF|exact HA|eapply ArithmeticSuperdevelopmentTriangleNode.output_room;[exact T|exact Z]].
 - eapply ArithmeticSuperdevelopmentTriangleNode.application;[field M 2|field M 3|field M 4|exact T|exact HF|exact HA|exact Z].
 - destruct D as [_ [_ SC]].
   eapply (ArithmeticSuperdevelopmentTriangleBeta.local G (greedy p) (p 4) (p 5) (p 2) (p 3) (data_bound p) (s 0) (s 3) (s 4) (s 5) (s 6) x y v);[field M 2|field M 3|field M 4|exact S| |exact SC|exact T|exact HF|exact HA].
   intros [|[|[|[|[|[|[|i]]]]]]] h;try (cbn in h;lia).
   all: first [exact (data_obs G p _ _ _ 2 O)|exact (data_obs G p _ _ _ 2 X)|exact (data_obs G p _ _ _ 2 Y)|apply data_src,B;cbn;lia].
Defined.
Definition one G p k s v (M:derives G (setup p)) (S:need G p k s) (B:locals G k s (p 0)) (D:raw G k p s) (I:mapped G triangle k p s)
 (E:derives G (observed p (s 0) (input k s) (output k s))) (O:derives G (ob (greedy p) (s 0) (input k s) v)):
 derives G (pass (p 4) (p 5) (s 0) (output k s) v).
Proof.
 destruct (Bool.bool_dec (match k with Id=>true|_=>false end) true) as [J|J].
 - destruct k;try discriminate;eapply identity;[exact M|exact E|exact O].
 - assert (NJ:k<>Id) by (intro eq;subst;apply J;reflexivity).
   assert (I0:input k s=binary (tag (node k)) (s 1) (s 2)) by (destruct k;try reflexivity;contradiction).
   pose proof O as OO;rewrite I0 in OO.
   eapply ArithmeticParallelPassNodeAgreement.open_view;[eapply ArithmeticParallelPassNodeView.node;[field M 1|exact OO]|].
   intros K g mv x y Q;rewrite ArithmeticWorkerBodyParallelProgram.pass_rename,output_rename.
   eapply (at_node K (ren g p) k (ren g s) (rename_term g v) x y);[exact NJ|carried mv M setup_rename|exact (reindex _ _ _ mv p k s S)|exact (local_move G K g mv k s _ B)|exact (raw_move G K g mv k p s D)|exact (ih_move G K g mv k p s I)| | |exact Q].
   + pose proof (mv _ O) as H;rewrite ArithmeticParallelPassObservation.obs_rename,input_rename in H;exact H.
   + pose proof (mv _ E) as H;unfold observed in H;rewrite ArithmeticWorkerBodyParallelProgram.pass_rename,input_rename,output_rename in H;exact H.
Defined.
Definition claim_rule G p k s (M:derives G (setup p)) (S:need G p k s) (B:locals G k s (p 0)) (D:raw G k p s) (I:mapped G triangle k p s) (E:derives G (observed p (s 0) (input k s) (output k s))):
 derives G (claim p (s 0) (input k s) (output k s)).
Proof.
 apply all_intro,imp_intro,imp_intro.
 match goal with |-derives ?K _=>assert (mv:ArithmeticFusedZeroFrameWitnesses.move G K Datatypes.S) by (intros A H;do 2 apply under;apply renaming;exact H) end.
 unfold point.
 unfold shift_term;rewrite output_rename.
 eapply (one _ (ren Datatypes.S p) k (ren Datatypes.S s) (Var 0));[carried mv M setup_rename|exact (reindex _ _ _ mv p k s S)|exact (local_move _ _ _ mv k s _ B)|exact (raw_move _ _ _ mv k p s D)|exact (ih_move _ _ _ mv k p s I)| |].
 - pose proof (mv _ E) as H;unfold observed in H;rewrite ArithmeticWorkerBodyParallelProgram.pass_rename,input_rename,output_rename in H;exact H.
 - rewrite <-(input_rename k s Datatypes.S);apply here.
Defined.
Theorem triangle_edge G p n t u v (M:derives G (setup p)) (S:derives G (square p))
 (E:derives G (observed p n t u)) (O:derives G (ob (greedy p) n t v)):derives G (pass (p 4) (p 5) n u v).
Proof.
 eapply use;[|exact O];eapply (ArithmeticSuperdevelopmentSubstitutionRules.induction G triangle p);[eapply and_left;exact M| |exact E].
 intros K g mv q h k s B F D I.
 eapply claim_rule;[rewrite (setup_ext q (ren g p) h);carried mv M setup_rename|apply plain;rewrite (square_ext q (ren g p) h);carried mv S square_rename|exact B|exact D|exact I|exact F].
Qed.
End ArithmeticSuperdevelopmentTriangle.
Print Assumptions ArithmeticSuperdevelopmentTriangle.triangle_edge.
