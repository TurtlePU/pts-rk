(** Install the transformed physical erasure clause. Its product premises are
    the two reconstructed zero shifts, over the actual transformed children. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticSuccessorDeductions ArithmeticCallArguments ArithmeticShiftFunctionality.
From ManuscriptErasureShift Require Export Rebuild History.
From ManuscriptProbeDepth Require DepthCalls DepthInstall.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingRows ErasureFunctionViews.
From ManuscriptArithmeticEquations Require EquationRows.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptErasureScope Require Six.
From ManuscriptPassRounds Require RoundLogic.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Ltac read P:=first[exact(P 0 _ eq_refl)|exact(P 1 _ eq_refl)|exact(P 2 _ eq_refl)|exact(P 3 _ eq_refl)|exact(P 4 _ eq_refl)|exact(P 5 _ eq_refl)].
Lemma budget G a s x k w(F:derives G(funded a))(B:regs_fit G a s x)(P:arcs G a s x k w):
 Workspace.small G(target s x w)(a 6).
Proof.
 pose(b:=base _ _ F).
 assert(old:forall i,i<arity(rule s)->derives G(Le(x i)(a 6)))
 by(intros i h;exact(transitive _ _ _ _ (original_reg _ _ _ (B i h))(reg_room _ _ b))).
 assert(n:derives G(Le(Succ(x 0))(a 6)))by(apply(degree_room _ _ _ b);apply B;destruct s;cbv;lia).
 assert(new:forall i j,nth_error(jobs s x k)i=Some j->derives G(Le(w i)(a 6)))by(intros i j h;exact(field _ _ _ _ _ 2(P _ _ h))).
 destruct s;intro i;unfold target;destruct i as [|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]];first[exact n|apply old;cbv;lia|exact(new 0 _ eq_refl)|exact(new 1 _ eq_refl)|
 exact(new 2 _ eq_refl)|exact(new 3 _ eq_refl)|exact(new 4 _ eq_refl)|exact(new 5 _ eq_refl)|apply zero|destruct i;apply zero].
Qed.
Definition children G a s x k w(K:derives G(Le k(x 0)))(P:arcs G a s x k w)
 (sites:sites G(a 0)(a 3)(Succ(a 2))(a 1)s x)(ih:smaller G a(full s x)):
 derives G(EquationRows.rows(a 11)(Succ(a 10))(recursive_rows(rule s)(target s x w))).
Proof.
 destruct sites as [C O];destruct s;try solve[apply eq_reflexivity].
 - apply DepthInstall.rows_cons;[|apply DepthInstall.rows_cons;[|apply eq_reflexivity]].
   + exact(ih (x 0)(x 3)(x 9)k(w 0)(w 2) ltac:(apply DepthCalls.domain) K(C 0 _ _ eq_refl)(P 0 _ eq_refl)(P 2 _ eq_refl)).
   + exact(ih (Succ(x 0))(x 4)(x 10)(Succ k)(w 1)(w 3) ltac:(apply DepthCalls.bin_right) (ArithmeticSuccessorDeductions.successor_monotone _ _ _ K)(C 1 _ _ eq_refl)(P 1 _ eq_refl)(P 3 _ eq_refl)).
 - apply DepthInstall.rows_cons;[|apply DepthInstall.rows_cons;[|apply eq_reflexivity]].
   + exact(ih (x 0)(x 1)(x 3)k(w 0)(w 2) ltac:(apply DepthCalls.bin_left) K(C 0 _ _ eq_refl)(P 0 _ eq_refl)(P 2 _ eq_refl)).
   + exact(ih (Succ(x 0))(x 2)(x 4)(Succ k)(w 1)(w 3) ltac:(apply DepthCalls.bin_right) (ArithmeticSuccessorDeductions.successor_monotone _ _ _ K)(C 1 _ _ eq_refl)(P 1 _ eq_refl)(P 3 _ eq_refl)).
 - apply DepthInstall.rows_cons;[|apply DepthInstall.rows_cons;[|apply eq_reflexivity]].
   + exact(ih (x 0)(x 1)(x 3)k(w 0)(w 2) ltac:(apply DepthCalls.bin_left) K(C 0 _ _ eq_refl)(P 0 _ eq_refl)(P 2 _ eq_refl)).
   + exact(ih (x 0)(x 2)(x 4)k(w 1)(w 3) ltac:(apply DepthCalls.bin_right) K(C 1 _ _ eq_refl)(P 1 _ eq_refl)(P 3 _ eq_refl)).
Qed.
Lemma external G a s x k w(F:derives G(funded a))(B:regs_fit G a s x)(K:derives G(Le k(x 0)))(P:arcs G a s x k w)
 (S:sites G(a 0)(a 3)(Succ(a 2))(a 1)s x):derives G(EquationRows.rows(a 9)(Succ(a 8))(original(rule s)(target s x w))).
Proof.
 destruct S as [C O];destruct s;repeat first[apply DepthInstall.rows_cons|solve[apply eq_reflexivity]|
 solve[eapply(old_end _ _ _ _ F);first[exact(O 0 _ _ eq_refl)|exact(O 1 _ _ eq_refl)|exact(O 2 _ _ eq_refl)|exact(O 3 _ _ eq_refl)]]].
 - exact(complete _ _ _ _ _ _ _ _ F K(erased _ _ _ _ _ F(C 0 _ _ eq_refl))(O 4 _ _ eq_refl)(P 2 _ eq_refl)(P 4 _ eq_refl)).
 - exact(complete _ _ _ _ _ _ _ _ F K(family_scope _ _ _ _ F(B 0 ltac:(cbv;lia))(B 10 ltac:(cbv;lia))(erased _ _ _ _ _ F(C 1 _ _ eq_refl)))
   (O 5 _ _ eq_refl)(family _ _ _ _ _ F B K P)(P 5 _ eq_refl)).
Qed.
Theorem write G a s x k w u v(F:derives G(funded a))(B:regs_fit G a s x)(K:derives G(Le k(x 0)))(P:arcs G a s x k w)
 (S:sites G(a 0)(a 3)(Succ(a 2))(a 1)s x)(ih:smaller G a(full s x))(nonvar:s<>evar)
 (L:derives G(graph(a 6)(a 7)k(full s x)u))(R:derives G(graph(a 6)(a 7)k(ErasureFunctionViews.raw s x)v)):
 derives G(erases(a 10)(a 11)(Succ(x 0))u v).
Proof.
 pose(b:=base _ _ F);pose(t:=target s x w);pose(gs:=graphs _ _ _ _ _ _ F B K P S nonvar).
 assert(guard:derives G(condition(rule s)t))by(destruct s;first[contradiction|apply eq_reflexivity]).
 pose(c:=Six.write _ _ _ _ _ _ s t (target_six _ _ b)(budget _ _ _ _ _ _ F B P)(six_room _ _ b)
 (children _ _ _ _ _ _ K P S ih)(external _ _ _ _ _ _ F B K P S)guard).
 eapply(ArithmeticCallArguments.three_equal _ _ _ _ (t 0));[destruct s;apply eq_reflexivity|
 exact(ArithmeticShiftFunctionality.shift_unique _ _ _ _ _ _ _ (shift_raw _ _ b)(fst gs)L)|
 exact(ArithmeticShiftFunctionality.shift_unique _ _ _ _ _ _ _ (shift_raw _ _ b)(snd gs)R)|exact c].
Qed.
Print Assumptions write.
