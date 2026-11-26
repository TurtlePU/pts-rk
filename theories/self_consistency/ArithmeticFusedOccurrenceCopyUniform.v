(** Hereditary product queries combined with all original declaration
    selectors. These are the literal callbacks of the uniform physical
    history, including its actual ranked output under a retained binder. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedSubstitutionNodeData ArithmeticRankedCompactRows ArithmeticBinaryConstructors
 ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticUniformSweepSite ArithmeticUniformSweepChildren ArithmeticUniformSweepWitness
 ArithmeticUniformSweepStructural ArithmeticUniformSweepProvenance ArithmeticUniformSweepBetaSource ArithmeticUniformSweepNodeFrame ArithmeticLiftedPassInvariant
 ArithmeticFusedSelectedOrigins ArithmeticFusedSelectedOriginRules ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopyTreeBuild ArithmeticFusedOccurrenceCopyTreeView
 ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedOccurrenceCopyStructural.
Module ArithmeticFusedOccurrenceCopyUniform.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases.
Local Abbreviation lexical:=ArithmeticFusedSelectedOrigins.motive. Local Abbreviation deep Q:=(ArithmeticFusedOccurrenceCopyDeep.nested lexical Q).
Local Abbreviation core Q:=(ArithmeticFusedOccurrenceCopyMotive.linked(deep Q)Q). Local Abbreviation full Q:=(ArithmeticFusedOccurrenceCopyDeep.observed lexical Q).
Local Abbreviation site:=ArithmeticUniformSweepSite.site. Local Abbreviation edge:=ArithmeticUniformSweepWitness.edge. Local Abbreviation transition:=ArithmeticUniformSweepWitness.transition.
Local Abbreviation results:=ArithmeticUniformSweepSite.results. Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape. Local Abbreviation dest:=ArithmeticUniformSweepNodeFrame.dest.
Local Abbreviation out:=ArithmeticUniformSweepNodeFrame.out. Local Abbreviation frame:=ArithmeticUniformSweepStructural.frame.
Local Abbreviation good:=ArithmeticFusedOccurrenceCopyTreeLive.good. Local Abbreviation local:=ArithmeticFusedOccurrenceCopyMotive.local.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation rooms:=ArithmeticFusedOccurrenceCopyTreeBuild.rooms.
Definition bare G Q p q d k s u (S:site G(full Q)p q d k s u):site G lexical p q d k s u.
Proof.
 constructor;[exact (ArithmeticUniformSweepSite.supplied0 S)| |exact (ArithmeticUniformSweepSite.checked S)|exact (ArithmeticUniformSweepSite.clauses S)|exact (ArithmeticUniformSweepSite.cap S)|exact (ArithmeticUniformSweepSite.parent S)| |exact (ArithmeticUniformSweepSite.source_scoped S)|exact (ArithmeticUniformSweepSite.real S)].
 - do 4 eapply and_left;exact (ArithmeticUniformSweepSite.enabled S).
 - do 4 eapply and_left;exact (ArithmeticUniformSweepSite.before S).
Defined.
Definition leaf G Q p q d v s u (S:site G(full Q)p q d(Leaf v)s u):
 derives G(edge(core Q)p(s 1)(source(Leaf v)s)(stamp(Leaf v)s)(grade(Leaf v)s)Zero(source(Leaf v)s)(stamp(Leaf v)s)Zero).
Proof.
 apply ArithmeticFusedOccurrenceCopyMotive.insert_edge;[apply ArithmeticFusedOccurrenceCopyDeep.edge_in,ArithmeticFusedSelectedOrigins.edge|].
 pose (L:=ArithmeticFusedOccurrenceCopyMotive.start G (deep Q) Q p q d(Leaf v)s u S);eapply and_right;exact L.
Defined.
Theorem descend G Q p q d b v s u (S:site G(full Q)p q d(shape b v)s u):derives G(ArithmeticUniformSweepChildren.origins(core Q)p(shape b v)s).
Proof.
 pose (old:=ArithmeticFusedSelectedOriginRules.descend G p q d b v s u (bare G Q p q d(shape b v)s u S)).
 pose (parent:=ArithmeticFusedOccurrenceCopyDeep.start G lexical Q p q d(shape b v)s u S).
 assert (children:derives G(And(good Q p(s 1)(s 2)(s 4))(good Q p(next(node(shape b v))(s 1))(s 3)(s 5)))).
 { destruct b,v;first[exact (ArithmeticFusedOccurrenceCopyTreeLive.children G Q p true true (s 1)(s 2)(s 3)(s 4)(s 5)(s 11)(s 10)parent)|
 exact (ArithmeticFusedOccurrenceCopyTreeLive.children G Q p true false (s 1)(s 2)(s 3)(s 4)(s 5)Zero(s 10)parent)|
 exact (ArithmeticFusedOccurrenceCopyTreeLive.children G Q p false false (s 1)(s 2)(s 3)(s 4)(s 5)(s 10)Zero parent)]. }
 apply and_intro;apply ArithmeticFusedOccurrenceCopyDeep.install;first[exact(and_left _ _ _ old)|exact(and_right _ _ _ old)|exact(and_left _ _ _ children)|exact(and_right _ _ _ children)].
Qed.
Definition room G p d n t l g h (D:derives G(ArithmeticUniformStampObservers.row p d n t l g h)):derives G(rooms p n t l).
Proof.
 pose (R:=and_left _ _ _ D);pose (B:=fun i=>ArithmeticRankedCompactRows.field G (pars p) d n t l g h i R).
 apply and_intro;[exact (B 1)|apply and_intro;[exact(B 2)|exact(B 3)]].
Defined.
Theorem retained G Q p q d b v s u x y l r h j (S:site G(full Q)p q d(shape b v)s u)
 (V:derives G(results(full Q)p d(shape b v)s x y l r h j))(F:frame G p b v s d x y l r h j)
 (L:derives G(local Q p(s 1)(source(dest b v)(out b s d x y l r h j))(stamp(dest b v)(out b s d x y l r h j)))):
 derives G(transition(core Q)p(s 1)(source(shape b v)s)(stamp(shape b v)s)(grade(shape b v)s)(flag(shape b v))
 (source(dest b v)(out b s d x y l r h j))(stamp(dest b v)(out b s d x y l r h j))(flag(dest b v))).
Proof.
 pose (moved:=ArithmeticUniformSweepStructural.advance G p b v s d x y l r h j F).
 pose (base:=ArithmeticFusedSelectedOriginRules.advance G p q d(shape b v)s u (source(dest b v)(out b s d x y l r h j))(stamp(dest b v)(out b s d x y l r h j))(flag(dest b v)) (bare _ _ _ _ _ _ _ _ S)(and_right _ _ _ (and_right _ _ _ moved))).
 apply and_intro.
 - apply ArithmeticFusedOccurrenceCopyDeep.install;[eapply and_left;exact base|].
   pose (bounds:=room _ _ _ _ _ _ _ _ (and_left _ _ _ moved)).
   assert (X:derives G(good Q p(s 1)x l)) by (eapply ArithmeticFusedOccurrenceCopyDeep.root;eapply and_left;eapply and_right;eapply and_left;exact V).
   assert (Y:derives G(good Q p(next(node(shape b v))(s 1)) y r)) by (eapply ArithmeticFusedOccurrenceCopyDeep.root;eapply and_left;do 2 eapply and_right;exact V).
   destruct b,v;first[eapply (ArithmeticFusedOccurrenceCopyTreeBuild.node G Q p true true(s 1)x y l r(s 11)(s 10))|
     eapply (ArithmeticFusedOccurrenceCopyTreeBuild.node G Q p true false(s 1)x y l r Zero(s 10))|
     eapply (ArithmeticFusedOccurrenceCopyTreeBuild.node G Q p false false(s 1)x y l r(s 10)Zero)];first[exact bounds|exact L|exact X|exact Y].
 - apply ArithmeticFusedOccurrenceCopyMotive.insert_edge;[apply ArithmeticFusedOccurrenceCopyDeep.edge_in;eapply and_right;exact base|
   exact (ArithmeticFusedOccurrenceCopyStructural.retain G (deep Q) Q p q d b v s u x y l r h j S F)].
Qed.
End ArithmeticFusedOccurrenceCopyUniform.
Print Assumptions ArithmeticFusedOccurrenceCopyUniform.descend.
Print Assumptions ArithmeticFusedOccurrenceCopyUniform.retained.
