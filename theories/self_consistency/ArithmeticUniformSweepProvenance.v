(** The typing information consumed by numerical descent. A retained node
    uses the two actual child labels. At a contraction the typing invariant
    compares the two genuine product components and follows the very copy
    that built the chosen contractum label. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedSubstitutionNodeData ArithmeticUniformStampObservers ArithmeticUniformSweepNodeFrame ArithmeticUniformSweepStep ArithmeticUniformSweepStructural ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta ArithmeticUniformSweepSite ArithmeticUniformSweepChildren ArithmeticUniformSweepLeaves ArithmeticUniformSweepWitness ArithmeticUniformContractumSupply ArithmeticParallelPassViewSyntax ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticUniformSweepProvenance.
Import ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticUniformSweepSite.ArithmeticUniformSweepSite ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation transition:=ArithmeticUniformSweepWitness.transition.
Local Abbreviation edge:=ArithmeticUniformSweepWitness.edge.
Local Abbreviation origin:=ArithmeticUniformSweepWitness.origin.
Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape.
Local Abbreviation details:=ArithmeticParallelPassViewSyntax.details.
Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified.
Local Abbreviation worker:=ArithmeticUniformSweepBetaSource.worker.
Local Abbreviation align:=ArithmeticUniformSweepBetaSource.align.
Local Abbreviation head:=ArithmeticUniformSweepNodeFrame.header.
Local Abbreviation dest:=ArithmeticUniformSweepNodeFrame.dest.
Local Abbreviation out:=ArithmeticUniformSweepNodeFrame.out.
Definition call A p d old (s r:fs):=results A p d (Application old) s (binary TLam (r 2) (r 3)) (r 6) (r 4) (r 7) (r 5) (r 8).
Definition call_edges (q:fs) old (s r:fs):=And (Eq (r 0) (q 2)) (And (Eq (r 1) (q 1)) (details q (node (Application old)) (s 1) (s 2) (s 3) (r 9) (binary TLam (r 2) (r 3)) (r 6))).
Record rules A:=Rules {
 leaf:forall G p q d v s u,site G A p q d (Leaf v) s u->derives G (edge A p (s 1) (source (Leaf v) s) (stamp (Leaf v) s) (grade (Leaf v) s) Zero (source (Leaf v) s) (stamp (Leaf v) s) Zero);
 descend:forall G p q d b v s u,site G A p q d (shape b v) s u->derives G (ArithmeticUniformSweepChildren.origins A p (shape b v) s);
 retain:forall G p q d b v s u x y l r h j,site G A p q d (shape b v) s u->
 derives G (details q (node (shape b v)) (s 1) (s 2) (s 3) u x y)->
 derives G (results A p d (shape b v) s x y l r h j)->
 ArithmeticUniformSweepStructural.frame G p b v s d x y l r h j->
 derives G (transition A p (s 1) (source (shape b v) s) (stamp (shape b v) s) (grade (shape b v) s) (flag (shape b v)) (source (dest b v) (out b s d x y l r h j)) (stamp (dest b v) (out b s d x y l r h j)) (flag (dest b v)));
 compare:forall G p q d old s r P,site G A p q d (Application old) s (r 9)->derives G (call_edges q old s r)->derives G (call A p d old s r)->
 ArithmeticUniformSweepBetaSource.frame G p old s d r P->derives G (align s r);
 copy:forall G p q d old s r P,site G A p q d (Application old) s (r 9)->derives G (call_edges q old s r)->derives G (call A p d old s r)->
 ArithmeticUniformSweepBetaSource.frame G p old s d r P->derives G (align s r)->
 forall K f C l h,ext G K f->derives K (cert (ren f (worker p s r d)) C l h)->
 derives K (ArithmeticUniformSweepBeta.post (ren f p) (ren f s) (ren f r) (rn f d) l h)->
 derives K (transition A (ren f p) (rn f (s 1)) (source (Application old) (ren f s)) (stamp (Application old) (ren f s)) (rn f (s 10)) Zero (rn f (r 9)) l h)
}.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let q:=fresh in pose proof (and_right _ _ _ H) as q;get q].
Theorem retained G A p q d b v s u x y l r h j (laws:rules A) (S:site G A p q d (shape b v) s u) (D:derives G (details q (node (shape b v)) (s 1) (s 2) (s 3) u x y))
 (V:derives G (results A p d (shape b v) s x y l r h j)) (H:derives G (head b x)) (E:derives G (Eq u (source (dest b v) (out b s d x y l r h j)))):
 derives G (answer A p d (shape b v) s u).
Proof.
 pose proof (supplied0 S) as m;pose proof (and_left _ _ _ V) as L;pose proof (and_right _ _ _ V) as R.
 pose proof (destination G p q d _ _ _ m (source_scoped S) (real S)) as sc.
 assert (F:ArithmeticUniformSweepStructural.frame G p b v s d x y l r h j).
 { constructor;[get m|exact (parent S)|exact (clauses S)|get m| |exact H|get L|get R].
   eapply ArithmeticFactTransport.transport;[|exact sc];split;[apply eq_reflexivity|split;[exact E|exact tt]]. }
 eapply ArithmeticUniformSweepLeaves.endpoint;[apply symmetry;exact E|].
 eapply ArithmeticUniformSweepWitness.pack;[exact (ArithmeticUniformSweepStructural.advance _ _ _ _ _ _ _ _ _ _ _ _ F)|exact (retain A laws _ _ _ _ _ _ _ _ _ _ _ _ _ _ S D V F)].
Qed.
Theorem contracted G A p q d old s r P (laws:rules A) (S:site G A p q d (Application old) s (r 9)) (D:derives G (call_edges q old s r)) (V:derives G (call A p d old s r))
 (F:ArithmeticUniformSweepBetaSource.frame G p old s d r P):derives G (answer A p d (Application old) s (r 9)).
Proof. pose proof (compare A laws _ _ _ _ _ _ _ _ S D V F) as eq0.
 eapply (ArithmeticUniformSweepBeta.advance _ _ _ _ _ _ _ _ F eq0);intros K f C l h m cp step;rewrite answer_ren.
 eapply ArithmeticUniformSweepWitness.pack;[exact step|exact (copy A laws _ _ _ _ _ _ _ _ S D V F eq0 K f C l h m cp step)].
Qed.
End ArithmeticUniformSweepProvenance.
Print Assumptions ArithmeticUniformSweepProvenance.retained.
Print Assumptions ArithmeticUniformSweepProvenance.contracted.
