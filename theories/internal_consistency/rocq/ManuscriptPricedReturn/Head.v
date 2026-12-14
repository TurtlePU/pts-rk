(** The firing instruction exposes both lambda heads and the two literal
    substitutions. The output wires are the ones in the pass table. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticFactTransport.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require DegreeProgram PassRows LinkFunction.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation cut W R u b x := (fact R(Succ W)Substitute[Zero;u;b;x]).

Theorem open_hit G W R V H d F L U N x y Z
 (pass:derives G(DegreeProgram.table V W R H))(link:derives G(DegreeProgram.link V H d F L U N x y(Succ Zero)))
 (use:forall J f,TypingViews.moves G J f->forall A b ca cb hb,
  derives J(Eq(rn f F)(TypingProgram.lam A b))->
  derives J(Eq(rn f L)(TypingProgram.lam(SubjectTags.grades ca cb)hb))->
  derives J(cut(rn f W)(rn f R)(rn f U)b(rn f x))->
  derives J(cut(rn f W)(rn f R)(rn f N)hb(rn f y))->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply(PassRows.inspect _ _ _ _ _ Children _ _ pass link);intros ins ok op J f l m E guard rec orig.
 destruct(PassRows.same ins(DegreeProgram.compare DegreeProgram.hit))as [->|ne].
 - apply(use J f m (l 1)(l 2)(l 3)(l 4)(l 5));[apply symmetry;exact(E 1)|apply symmetry;exact(E 2)| |].
   + eapply(ArithmeticFactTransport.transport _ _ _ _ [Zero;l 6;l 2;l 11]);
     [exact(eq_reflexivity _ _,(E 3,(eq_reflexivity _ _,(E 5,tt))))|exact(orig 3 _ _ eq_refl)].
   + eapply(ArithmeticFactTransport.transport _ _ _ _ [Zero;l 7;l 5;l 12]);
     [exact(eq_reflexivity _ _,(E 4,(eq_reflexivity _ _,(E 6,tt))))|exact(orig 4 _ _ eq_refl)].
 - assert(stay:LinkFunction.kept ins=true)by(destruct ins;try reflexivity;destruct k;try reflexivity;contradiction).
   destruct(LinkFunction.kept_character ins l op stay)as [_ [_ flag]];pose proof(E 7)as c;rewrite flag in c.
   apply false_elim;exact(imp_elim _ _ _(arithmetic J _ (successor_nonzero Zero))(symmetry _ _ _ c)).
Qed.
Print Assumptions open_hit.
