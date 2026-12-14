(** Replay the erasures, signed equality and typing children used by a
    parent rule. The lambda telescope reads its erasure from the body. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticOrderDeductions ArithmeticLogicalDeductions ArithmeticBinaryConstructors.
From ManuscriptArithmeticTyping Require Import TypingProgram GradeInduction.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptProbeDepth Require DepthRoom DepthEndpoint.
From ManuscriptProbeTelescope Require WeakBinder WeakRows WeakGoal WeakState ContextSize TypedContext DomainRow.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation env:=WeakState.env. Local Abbreviation rn:=rename_term. Local Abbreviation ext:=TypingProgram.extend.
Section Services.
Context G (p:env) (R:derives G(WeakState.resources p)).
Local Definition tables:=and_left _ _ _ R.
Lemma code n s u (old:derives G(fact(p 1)(Succ(p 0))Code[n;s;u])):
 derives G(fact(p 5)(Succ(p 4))Code[Succ n;s;u]).
Proof. eapply(DepthEndpoint.code _ (p 0)(p 1)(p 3)(p 2)(p 4)(p 5)(p 6)(p 7));first [exact old|WeakState.take tables]. Qed.
Lemma signed n c s u (old:derives G(fact(p 1)(Succ(p 0))Tree[n;c;s;u])):
 derives G(fact(p 5)(Succ(p 4))Tree[Succ n;c;s;u]).
Proof. eapply(DepthEndpoint.signed _ (p 0)(p 1)(p 3)(p 2)(p 4)(p 5)(p 6)(p 7));first [exact old|WeakState.take tables]. Qed.
Lemma raw op xs (old:derives G(fact(p 2)(Succ(p 3))op xs)):derives G(fact(p 7)(Succ(p 6))op xs).
Proof. exact(DepthRoom.promote G (WeakState.service p) op xs tables old). Qed.
Lemma binder n D E F L A k g c s T b
 (C:derives G(WeakState.context p n D E F L))
 (J:derives G(typed(p 0)(p 1)(Succ n)(ext D A)(ext E g)c s T b))
 (N:derives G(fact(p 2)(Succ(p 3))Natural[k;g])) (domain:derives G(Le A(p 0)))(grade:derives G(Le g(p 0))):
 derives G(WeakState.context p(Succ n)(ext D A)(ext E g)(ext F A)(ext L g)).
Proof.
 assert(M:derives G(TypingProgram.model(p 0)(p 2)(Succ(p 3))(p 1)))by (WeakState.take tables).
 pose proof(TypedContext.from_typing _ _ _ _ _ _ _ _ _ _ _ _ M J)as wf.
 pose proof(Workspace.field _ _ _ _ _ 0 J)as depth.
 eapply(DomainRow.with_erasure _ _ _ _ _ _ _ _ _ _ _ M wf);intros K f mv y er.
 rewrite WeakState.context_ren;unfold ext;rewrite !ArithmeticBinaryConstructors.binary_rename.
 pose proof(mv _ R)as r;rewrite WeakState.setup_ren in r.
 pose proof(mv _ C)as pre;rewrite WeakState.context_ren in pre.
 pose proof(mv _ N)as number;rewrite fact_rename in number.
 apply(WeakBinder.lift _ _ _ _ _ _ _ _ _ _ _ r pre er number (mv _ depth)(mv _ domain)(mv _ grade)).
Qed.
Lemma recurse k a j ys F L (hit:nth_error(recursive_rows k a)j=Some(ArithmeticCheckerProgram.Rule,ys))
 (J:TypingViews.premises G(p 1)(Succ(p 0))(recursive_rows k a))(I:WeakRows.children G p k a)
 (C:derives G(WeakState.context p(nth 0 ys Zero)(nth 1 ys Zero)(nth 2 ys Zero)F L)):
 derives G(WeakRows.output p ys F L).
Proof.
 pose proof(I j _ hit)as ready;rewrite WeakGoal.at_fields in ready.
 pose proof(Workspace.field _ _ _ _ _ 0 (J j _ _ hit))as depth.
 pose proof(and_left _ _ _ C)as pair.
 eapply (WeakGoal.use _ p (TypingInduction.regs ys) F L ready);[| |exact C].
 all:eapply ArithmeticOrderDeductions.transitive;[eapply ContextSize.fits;[exact depth|first [exact(and_left _ _ _ pair)|exact(and_right _ _ _ pair)]]|WeakState.take R].
Qed.
End Services.
Print Assumptions binder.
