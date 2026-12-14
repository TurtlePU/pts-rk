(** Actual edges for all numerical sweep branches. In a beta branch both
    child edges and the contractum use the paired observations from the
    source and the corresponding fresh copy certificate. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticScopeViews ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedSubstitutionNodeData ArithmeticRankedSubstitutionResult ArithmeticRankedSubstitutionBudget ArithmeticStampCopyStorage ArithmeticStampCopySupply ArithmeticGuardedContractumAmbient ArithmeticUniformSweepStep ArithmeticUniformSweepNodeFrame ArithmeticUniformSweepWitness ArithmeticUniformSweepSite ArithmeticUniformSweepProvenance ArithmeticUniformSweepStructural ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta ArithmeticUniformContractumSupply ArithmeticParallelPassViewSyntax ArithmeticOffsetSubstitutionSetup ArithmeticLiftedPassStorage ArithmeticLiftedPassRows ArithmeticLiftedPassInvariant ArithmeticLiftedPassBeta ArithmeticLiftedPassRigid ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses.
Module ArithmeticLiftedPassEdges.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticUniformSweepSite.ArithmeticUniformSweepSite ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation graph:=ArithmeticLiftedPassRows.edge.
Local Abbreviation ready:=ArithmeticLiftedPassStorage.ready.
Local Abbreviation deco:=ArithmeticLiftedPassInvariant.decorate.
Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape.
Local Abbreviation dest:=ArithmeticUniformSweepNodeFrame.dest.
Local Abbreviation out:=ArithmeticUniformSweepNodeFrame.out.
Local Abbreviation details:=ArithmeticParallelPassViewSyntax.details.
Local Abbreviation call:=ArithmeticUniformSweepProvenance.call.
Local Abbreviation call_edges:=ArithmeticUniformSweepProvenance.call_edges.
Local Abbreviation worker:=ArithmeticUniformSweepBetaSource.worker.
Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified.
Local Abbreviation post:=ArithmeticUniformSweepBeta.post.
Definition children G A p d k s x y a b h j (V:derives G (results (deco A) p d k s x y a b h j)):
 derives G (And (graph p (s 1) (s 2) (s 4) x a) (graph p (next (node k) (s 1)) (s 3) (s 5) y b)).
Proof. apply and_intro;eapply ArithmeticLiftedPassInvariant.trace_out;do 2 eapply and_right;first [eapply and_left;exact V|eapply and_right;exact V]. Defined.
Definition leaf G A p q d v s u (S:site G (deco A) p q d (Leaf v) s u):derives G (graph p (s 1) (source (Leaf v) s) (stamp (Leaf v) s) (source (Leaf v) s) (stamp (Leaf v) s)).
Proof. pose proof (ArithmeticLiftedPassInvariant.graphs _ _ _ _ (enabled S)) as M;eapply ArithmeticLiftedPassRows.leaf;[do 3 eapply and_right;exact M|exact (parent S)]. Defined.
Theorem retained G A p q d b v s u x y l r h j (S:site G (deco A) p q d (shape b v) s u) (D:derives G (details q (node (shape b v)) (s 1) (s 2) (s 3) u x y))
 (V:derives G (results (deco A) p d (shape b v) s x y l r h j)) (F:ArithmeticUniformSweepStructural.frame G p b v s d x y l r h j):
 derives G (graph p (s 1) (source (shape b v) s) (stamp (shape b v) s) (source (dest b v) (out b s d x y l r h j)) (stamp (dest b v) (out b s d x y l r h j))).
Proof.
 pose proof (children _ _ _ _ _ _ _ _ _ _ _ _ V) as ch;pose proof (ArithmeticLiftedPassInvariant.graphs _ _ _ _ (enabled S)) as M;pose proof (and_left _ _ _ (ArithmeticUniformSweepStructural.advance _ _ _ _ _ _ _ _ _ _ _ _ F)) as dst.
 destruct b.
 - destruct v;[eapply (ArithmeticLiftedPassRows.binder _ _ true)|eapply (ArithmeticLiftedPassRows.binder _ _ false)];first [do 3 eapply and_right;exact M|eapply and_left;exact ch|eapply and_right;exact ch|exact (parent S)|exact dst].
 - pose proof (and_left _ _ _ (and_left _ _ _ (supplied0 S))) as rm.
   pose proof (ArithmeticScopeViews.node_children G AppNode (p 1) (p 3) (s 1) (s 2) (s 3) rm (source_scoped S)) as sc.
   pose proof (destination G p q d _ _ _ (supplied0 S) (and_left _ _ _ sc) (and_left _ _ _ D)) as sx;destruct v;eapply (ArithmeticLiftedPassRigid.advance G p q);first [exact M|exact rm|exact sx|exact (ArithmeticUniformSweepStructural.actual_head _ _ _ _ _ _ _ _ _ _ _ _ F)|eapply and_left;exact ch|eapply and_right;exact ch|exact (parent S)|exact dst].
Qed.
Lemma call_ren A p d old s r f:rename_formula f (call A p d old s r)=call A (ren f p) (rn f d) old (ren f s) (ren f r).
Proof. unfold call;rewrite results_ren,binary_rename;reflexivity. Qed.
Lemma call_edges_ren q old s r f:rename_formula f (call_edges q old s r)=call_edges (ren f q) old (ren f s) (ren f r).
Proof. unfold call_edges;cbn [rename_formula];rewrite ArithmeticParallelPassViewSyntax.details_rename,binary_rename;reflexivity. Qed.
Lemma cert_ext s t C l h (E:forall i,s i=t i):cert s C l h=cert t C l h.
Proof.
 unfold cert,ArithmeticStampCopySupply.copy_graph,ArithmeticGuardedContractumAmbient.copy,ArithmeticStampCopySupply.copy_cap,ArithmeticStampCopyStorage.cost,ArithmeticStampCopyStorage.scalar,ArithmeticRankedSubstitutionBudget.table,ArithmeticRankedSubstitutionBudget.cost,ArithmeticRankedSubstitutionBudget.scalar,ArithmeticRankedSubstitutionResult.bounds;repeat rewrite E;reflexivity.
Qed.
Theorem copied G A p q d old s r P (S:site G (deco A) p q d (Application old) s (r 9)) (D:derives G (call_edges q old s r)) (V:derives G (call (deco A) p d old s r)) (F:ArithmeticUniformSweepBetaSource.frame G p old s d r P)
 K f C l h (m:ext G K f) (cp:derives K (cert (ren f (worker p s r d)) C l h)) (N:derives K (post (ren f p) (ren f s) (ren f r) (rn f d) l h)):
 derives K (graph (ren f p) (rn f (s 1)) (source (Application old) (ren f s)) (stamp (Application old) (ren f s)) (rn f (r 9)) l).
Proof.
 pose proof (lift _ _ _ _ _ _ _ _ _ _ m S) as ss;pose proof (m _ V) as vv;rewrite call_ren in vv;pose proof (m _ D) as dd;rewrite call_edges_ren in dd.
 rewrite (cert_ext _ _ _ _ _ (ArithmeticUniformSweepBeta.worker_ren p s r d f)) in cp.
 pose proof (children _ _ _ _ _ _ _ _ _ _ _ _ vv) as ch.
 eapply (ArithmeticLiftedPassBeta.install_beta K (ren f p) (ren f q) old (ren f s) (rn f d) (ren f r) (ArithmeticOffsetSubstitutionSetup.rename_parameters f P) C l h);[exact (ArithmeticLiftedPassInvariant.graphs _ _ _ _ (enabled ss))|exact dd|exact (ArithmeticUniformSweepBeta.lift G p old s d r P K f m F)|exact cp|exact N|exact (parent ss)|eapply and_left;exact ch|eapply and_right;exact ch].
Qed.
End ArithmeticLiftedPassEdges.
Print Assumptions ArithmeticLiftedPassEdges.retained.
Print Assumptions ArithmeticLiftedPassEdges.copied.
