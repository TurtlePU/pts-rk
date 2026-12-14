(** At a physical beta, bounded induction reconstructs the whole output
    tree from the active copy. The binary edge separately asks for the
    preceding operand or retained callee body at the original caller. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticRankedRedexProgram ArithmeticUniformStampObservers ArithmeticUniformRankedNodes ArithmeticUniformSweepWitness
 ArithmeticUniformSweepSite ArithmeticUniformSweepBetaSource ArithmeticUniformSweepProvenance ArithmeticUniformContractumSupply ArithmeticUniformSweepBeta
 ArithmeticFusedSelectedOrigins ArithmeticFusedSelectedOriginRules ArithmeticFusedOccurrenceCopyBetaEdge ArithmeticFusedOccurrenceCopyUniform
 ArithmeticFusedOccurrenceCopyMotive ArithmeticFusedOccurrenceCopyDeep ArithmeticFusedOccurrenceCopyInduction ArithmeticFusedOccurrenceCopyActive
 ArithmeticFusedOccurrenceCopyActiveSite ArithmeticFusedOccurrenceCopyOperand ArithmeticFusedOccurrenceCopyTreeLive.
Module ArithmeticFusedOccurrenceCopyActiveDeadline.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation lexical:=ArithmeticFusedSelectedOrigins.motive. Local Abbreviation observed:=ArithmeticFusedOccurrenceCopyDeep.observed.
Local Abbreviation step:=ArithmeticUniformSweepWitness.transition. Local Abbreviation core Q:=(ArithmeticFusedOccurrenceCopyMotive.linked(ArithmeticFusedOccurrenceCopyDeep.nested lexical Q)Q).
Local Abbreviation body:=ArithmeticFusedOccurrenceCopyActive.motive. Local Abbreviation operand:=ArithmeticFusedOccurrenceCopyOperand.motive.
Local Abbreviation slots:=ArithmeticFusedOccurrenceCopyActiveSite.slots. Local Abbreviation table:=ArithmeticFusedOccurrenceCopyBetaEdge.tables.
Local Abbreviation input:=ArithmeticUniformSweepBetaSource.app. Local Abbreviation label:=ArithmeticUniformSweepBetaSource.label.
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation worker:=ArithmeticUniformSweepBetaSource.worker.
Local Abbreviation call:=ArithmeticUniformSweepProvenance.call. Local Abbreviation site:=ArithmeticUniformSweepSite.site. Local Abbreviation op:=ArithmeticRankedRedexProgram.Application.
Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified. Local Abbreviation post:=ArithmeticUniformSweepBeta.post.
Local Abbreviation good:=ArithmeticFusedOccurrenceCopyTreeLive.good. Local Abbreviation routes:=ArithmeticFusedOccurrenceCopyBetaEdge.routes.
Definition fields p s r L d C:=slots(table p s r d C)(ArithmeticFusedOccurrenceCopyOperand.extras L(s 1)(r 6)(r 7)(s 7)).
Definition coverage G Q p s r L d C:=ArithmeticFusedOccurrenceCopyInduction.coverage G Q(body Q operand 10)10 p(fields p s r L d C).
Local Ltac get H:=first[exact H|exact (and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Theorem contractum G Q A p q d v s r L C a h (S:site G(observed A Q)p q d(op v)s(r 9))
 (V:derives G(call(observed A Q)p d v s r))(F:frame G p v s d r L)
 (cp:derives G(cert(worker p s r d)C a h))(N:derives G(post p s r d a h))
 (nodes:coverage G Q p s r L d C):derives G(good Q p(s 1)(r 9)a).
Proof.
 pose (M:=ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F).
 eapply (ArithmeticFusedOccurrenceCopyInduction.run G Q(body Q operand 10)10 p(fields p s r L d C)d(s 1)(r 9)a(s 10)h);
 [get M|eapply and_left;eapply and_left;exact N|exact nodes|exact (ArithmeticFusedOccurrenceCopyOperand.at_firing G Q A p q d v s r L C a h S V F cp)].
Qed.
Theorem from_tree G Q p q d v s r L C a h
 (S:site G(observed lexical Q)p q d(op v)s(r 9))(V:derives G(call(observed lexical Q)p d v s r))
 (F:frame G p v s d r L)(cp:derives G(cert(worker p s r d)C a h))(N:derives G(post p s r d a h))
 (tree:derives G(good Q p(s 1)(r 9)a))(returned:derives G(ArithmeticFusedOccurrenceCopyMotive.answers Q p(s 1)(input s)(label s)(r 9)a)):
 derives G(step(core Q)p(s 1)(input s)(label s)(s 10)Zero(r 9)a h).
Proof.
 pose (lex:=ArithmeticFusedSelectedOriginRules.advance G p q d(op v)s(r 9)(r 9)a h (ArithmeticFusedOccurrenceCopyUniform.bare _ _ _ _ _ _ _ _ S)(and_right _ _ _ (and_right _ _ _ N))).
 apply and_intro.
 - apply ArithmeticFusedOccurrenceCopyDeep.install;[eapply and_left;exact lex|exact tree].
 - apply ArithmeticFusedOccurrenceCopyMotive.insert_edge;[apply ArithmeticFusedOccurrenceCopyDeep.edge_in;eapply and_right;exact lex|].
   exact returned.
Qed.
Theorem at_return G Q p q d v s r L C a h
 (S:site G(observed lexical Q)p q d(op v)s(r 9))(V:derives G(call(observed lexical Q)p d v s r))
 (F:frame G p v s d r L)(cp:derives G(cert(worker p s r d)C a h))(N:derives G(post p s r d a h))
 (nodes:coverage G Q p s r L d C)(returned:derives G(ArithmeticFusedOccurrenceCopyMotive.answers Q p(s 1)(input s)(label s)(r 9)a)):
 derives G(step(core Q)p(s 1)(input s)(label s)(s 10)Zero(r 9)a h).
Proof. exact(from_tree G Q p q d v s r L C a h S V F cp N (contractum G Q lexical p q d v s r L C a h S V F cp N nodes)returned). Qed.
Theorem at_copy G Q p q d v s r L C a h
 (S:site G(observed lexical Q)p q d(op v)s(r 9))(V:derives G(call(observed lexical Q)p d v s r))
 (F:frame G p v s d r L)(cp:derives G(cert(worker p s r d)C a h))(N:derives G(post p s r d a h))
 (nodes:coverage G Q p s r L d C)(requests:routes G Q p(table p s r d C)s r(s 1)(input s)(label s)):
 derives G(step(core Q)p(s 1)(input s)(label s)(s 10)Zero(r 9)a h).
Proof. eapply (at_return G Q p q d v s r L C a h S V F cp N nodes);exact (ArithmeticFusedOccurrenceCopyBetaEdge.from_certificate G lexical Q p q d v s r L C a h(input s)(label s) S V F cp N requests). Qed.
End ArithmeticFusedOccurrenceCopyActiveDeadline.
Print Assumptions ArithmeticFusedOccurrenceCopyActiveDeadline.at_copy.
