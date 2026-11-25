(** Use the fixed lifted transition in the typing proof. At each node the
    implementation supplies both child edges and discharges every new graph
    edge, including the result of the real stamp copy. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedSubstitutionNodeData ArithmeticUniformStampObservers ArithmeticUniformSweepNodeFrame ArithmeticUniformSweepStep ArithmeticUniformSweepStructural ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta ArithmeticRankedOccurrenceInduction ArithmeticLiftedPassInvariant ArithmeticLiftedPassEdges ArithmeticUniformSweepProvenance ArithmeticUniformSweepSite ArithmeticUniformSweepChildren ArithmeticUniformSweepLeaves ArithmeticUniformSweepWitness ArithmeticUniformContractumSupply ArithmeticParallelPassViewSyntax ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticLiftedPassRules.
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
Local Abbreviation call:=ArithmeticUniformSweepProvenance.call.
Local Abbreviation call_edges:=ArithmeticUniformSweepProvenance.call_edges.
Local Abbreviation deco:=ArithmeticLiftedPassInvariant.decorate.
Record typing A:=Typing {
 leaf:forall G p q d v s u,site G (deco A) p q d (Leaf v) s u->derives G (edge A p (s 1) (source (Leaf v) s) (stamp (Leaf v) s) (grade (Leaf v) s) Zero (source (Leaf v) s) (stamp (Leaf v) s) Zero);
 descend:forall G p q d b v s u,site G (deco A) p q d (shape b v) s u->derives G (ArithmeticUniformSweepChildren.origins A p (shape b v) s);
 retain:forall G p q d b v s u x y l r h j,site G (deco A) p q d (shape b v) s u->
 derives G (details q (node (shape b v)) (s 1) (s 2) (s 3) u x y)->
 derives G (results (deco A) p d (shape b v) s x y l r h j)->
 ArithmeticUniformSweepStructural.frame G p b v s d x y l r h j->
 derives G (transition A p (s 1) (source (shape b v) s) (stamp (shape b v) s) (grade (shape b v) s) (flag (shape b v)) (source (dest b v) (out b s d x y l r h j)) (stamp (dest b v) (out b s d x y l r h j)) (flag (dest b v)));
 compare:forall G p q d old s r P,site G (deco A) p q d (Application old) s (r 9)->derives G (call_edges q old s r)->derives G (call (deco A) p d old s r)->
 ArithmeticUniformSweepBetaSource.frame G p old s d r P->derives G (align s r);
 copy:forall G p q d old s r P,site G (deco A) p q d (Application old) s (r 9)->derives G (call_edges q old s r)->derives G (call (deco A) p d old s r)->
 ArithmeticUniformSweepBetaSource.frame G p old s d r P->derives G (align s r)->
 forall K f C l h,ext G K f->derives K (cert (ren f (worker p s r d)) C l h)->
 derives K (ArithmeticUniformSweepBeta.post (ren f p) (ren f s) (ren f r) (rn f d) l h)->
 derives K (transition A (ren f p) (rn f (s 1)) (source (Application old) (ren f s)) (stamp (Application old) (ren f s)) (rn f (s 10)) Zero (rn f (r 9)) l h)
}.
Theorem rules (A:ArithmeticRankedOccurrenceInduction.motive) (T:typing A):ArithmeticUniformSweepProvenance.rules (deco A).
Proof.
 constructor.
 - intros G p q d v s u S;eapply ArithmeticLiftedPassInvariant.trace_in;[exact (leaf A T _ _ _ _ _ _ _ S)|exact (ArithmeticLiftedPassEdges.leaf _ _ _ _ _ _ _ _ S)].
 - intros G p q d b v s u S;pose proof (descend A T _ _ _ _ _ _ _ _ S) as B;apply and_intro;apply ArithmeticLiftedPassInvariant.origin_in;[eapply and_left;exact B|eapply and_right;exact B].
 - intros G p q d b v s u x y l r h j S D V F;pose proof (retain A T _ _ _ _ _ _ _ _ _ _ _ _ _ _ S D V F) as P;apply and_intro;[apply ArithmeticLiftedPassInvariant.origin_in;eapply and_left;exact P|eapply ArithmeticLiftedPassInvariant.trace_in;[eapply and_right;exact P|exact (ArithmeticLiftedPassEdges.retained _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S D V F)]].
 - exact (compare A T).
 - intros G p q d old s r P S D V F E K f C l h m cp N;pose proof (copy A T _ _ _ _ _ _ _ _ S D V F E K f C l h m cp N) as O;apply and_intro;[apply ArithmeticLiftedPassInvariant.origin_in;eapply and_left;exact O|eapply ArithmeticLiftedPassInvariant.trace_in;[eapply and_right;exact O|exact (ArithmeticLiftedPassEdges.copied _ _ _ _ _ _ _ _ _ S D V F K f C l h m cp N)]].
Qed.
End ArithmeticLiftedPassRules.
Print Assumptions ArithmeticLiftedPassRules.rules.
