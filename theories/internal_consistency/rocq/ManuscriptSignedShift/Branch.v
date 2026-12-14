(** Join precisely the scoped-term and physical-child requests of one
    decoded clause; all three new numbers live in one EA context. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticArgumentPruning.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticEquations Require EquationProgram.
From ManuscriptArithmeticTyping Require TypingViews.
From ManuscriptSignedShift Require Export Edges.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Definition answer r x w i:=nth i [out r x w 1;out r x w 2;out r x w 3]Zero.
Lemma close G a r x k w (F:derives G(setup a))(K:derives G(Le k(x 0)))(B:regs_fit G(a 0)r x)(H:heads_fit G(a 0)r x)
 (O:ext G a r x)(P:children G a(inputs r x k)w)(A:amounts G a r x k w):derives G(ticket a(source r x k)).
Proof.
 pose proof(Edges.shifted _ _ _ _ _ _ F K B H P) as [sx ty];pose(c:=certificate _ _ _ _ _ _ F P).
 pose(d:=install _ _ _ _ _ _ F B H O P A).
 apply(pack _ _ _ (answer r x w)).
 - intros [|[|[|i]]] lt;first[exact(written_room _ _ _ _ F(H 1)c)|exact(field _ _ _ _ _ 2 sx)|exact(field _ _ _ _ _ 2 ty)|lia].
 - cases r;exact(and_intro _ _ _ c(and_intro _ _ _ sx(and_intro _ _ _ ty d))).
Qed.
Lemma ext_move G a r x J f(m:TypingViews.moves G J f)(O:ext G a r x):ext J(mapped(rn f)a)r(mapped(rn f)x).
Proof. intros j op ys eq;cases r;destruct j as [|[|[|[|j]]]];cbn[EquationProgram.syntax nth_error]in eq;
 try discriminate;try(destruct j;discriminate);injection eq as <- <-;
 first[exact(ltac:(pose proof(m _ (O 0 _ _ eq_refl))as h;rewrite fact_rename in h;exact h))|
 exact(ltac:(pose proof(m _ (O 1 _ _ eq_refl))as h;rewrite fact_rename in h;exact h))|
 exact(ltac:(pose proof(m _ (O 2 _ _ eq_refl))as h;rewrite fact_rename in h;exact h))|
 exact(ltac:(pose proof(m _ (O 3 _ _ eq_refl))as h;rewrite fact_rename in h;exact h))]. Qed.
Theorem build G a r x k (F:derives G(setup a))(K:derives G(Le k(x 0)))(B:regs_fit G(a 0)r x)(H:heads_fit G(a 0)r x)
 (O:ext G a r x)(offers:forall i j,nth_error(inputs r x k)i=Some j->derives G(ticket a j)):
 derives G(ticket a(source r x k)).
Proof.
 eapply(collect _ _ _ _ offers);intros J f m w rows;rewrite ticket_ren,source_ren.
 pose proof(m _ F)as F0;rewrite setup_ren in F0.
 eapply(close _ _ _ _ _ w F0 (m _ K));[intros i l;exact(m _ (B i l))|exact(heads_move _ _ _ _ _ _ m H)|exact(ext_move _ _ _ _ _ _ m O)| |].
 all:intros i j hit;rewrite <-inputs_ren,nth_error_map in hit;
 destruct(nth_error(inputs r x k)i)as [job|]eqn:E;inversion hit;subst;
 first[exact(snd(rows _ _ E))|exact(fst(rows _ _ E))].
Qed.
Print Assumptions build.
