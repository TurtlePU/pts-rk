(** Recover both substitutions on the physical hit, including the independent
    operand and body label wires, and copy them into the chosen raw checker. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticFactTransport ArithmeticBinaryConstructors.
From ManuscriptArithmeticPass Require DegreeProgram PassRows LinkFunction.
From ManuscriptArithmeticTyping Require Import TypingProgram.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Definition sub W R u b s:=fact R(Succ W)Substitute[Zero;u;b;s].
Definition both W R u b s h l m:=And(sub W R u b s)(sub W R h l m).
Lemma both_ren W R u b s h l m f:rename_formula f(both W R u b s h l m)=
 both(rn f W)(rn f R)(rn f u)(rn f b)(rn f s)(rn f h)(rn f l)(rn f m).
Proof. unfold both,sub;cbn[rename_formula];rewrite !fact_rename;reflexivity. Qed.

Theorem from_link G V H W R U P degree F L u h s m A b annotation l
 (raw:derives G(model W R(Succ W)))(target:derives G(model U P(Succ U)))(room:derives G(Le W U))
 (table:derives G(DegreeProgram.table V W R H))
 (hit:derives G(DegreeProgram.link V H degree F L u h s m(Succ Zero)))
 (subject:derives G(Eq(lam A b)F))(labels:derives G(Eq(lam annotation l)L)):
 derives G(both U P u b s h l m).
Proof.
 assert(rows:derives G(both W R u b s h l m)).
 { eapply(PassRows.inspect _ _ _ _ _ Children _ _ table hit);intros ins ok op J f a move E guard rec orig.
   destruct(PassRows.same ins(DegreeProgram.compare DegreeProgram.hit))as [->|ne].
   2:{ assert(stay:LinkFunction.kept ins=true)by(destruct ins;try reflexivity;destruct k;try reflexivity;contradiction).
       destruct(LinkFunction.kept_character ins a op stay)as [_ [_ flag]];pose proof(E 7)as c;rewrite flag in c.
       apply false_elim;exact(imp_elim _ _ _(arithmetic J _ (successor_nonzero Zero))(symmetry _ _ _ c)). }
   pose proof(move _ subject)as sf;pose proof(move _ labels)as lf;cbn[rename_formula]in sf,lf;
    unfold lam in sf,lf;rewrite ArithmeticBinaryConstructors.binary_rename in sf,lf.
   pose(full:=ArithmeticBinaryConstructors.binary_second _ TLam _ _ _ _ (transitivity _ _ _ _ (E 1)(symmetry _ _ _ sf))).
   pose(mark:=ArithmeticBinaryConstructors.binary_second _ TLam _ _ _ _ (transitivity _ _ _ _ (E 2)(symmetry _ _ _ lf))).
   rewrite both_ren;apply and_intro.
   - eapply(ArithmeticFactTransport.transport _ _ _ _ [Zero;a 6;a 2;a 11]);[exact(eq_reflexivity _ _,(E 3,(full,(E 5,tt))))|exact(orig 3 _ _ eq_refl)].
   - eapply(ArithmeticFactTransport.transport _ _ _ _ [Zero;a 7;a 5;a 12]);[exact(eq_reflexivity _ _,(E 4,(mark,(E 6,tt))))|exact(orig 4 _ _ eq_refl)]. }
 apply and_intro;eapply ArithmeticModelCarrier.original_fact;first[exact room|exact raw|exact target|exact(and_left _ _ _ rows)|exact(and_right _ _ _ rows)].
Qed.
Print Assumptions from_link.
