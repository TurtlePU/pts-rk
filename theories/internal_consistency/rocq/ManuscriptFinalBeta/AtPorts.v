(** Write the selected signed step on the comparison digit, using the
    independently chosen right occurrence and both compact endpoint Codes. *)
From Stdlib Require Import List Lia.
From ManuscriptFinalBeta Require Cut Signed Parts Paid.
From ManuscriptAnnotatedEquality Require Clock.
From ManuscriptFinalConv Require Evidence.
From ManuscriptMeasuredBeta Require Rows.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptHeightEquality Require Resources.
From ManuscriptArithmeticDecoration Require SubjectTags Storage.
From ManuscriptSourceSix Require SignedRows.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticBinaryConstructors.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R:=(fact R(Succ W)).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation red:=SignedRows.redex.
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation tag W H:=(SubjectTags.row(Storage.ceiling W)H).

Theorem signed G F O W R V H U P X K b z n A t u y l r
 (observer:derives G(model F O(Succ F)))(old:derives G(model W R(Succ W)))
 (joint:derives G(TypingProgram.model V R(Succ W)H))(dest:derives G(model U P(Succ U)))
 (recv:derives G(TypingProgram.model X P(Succ U)K))
 (wb:le G W b)(vb:le G V b)(fee:le G(Paid.limit b)z)(uw:le G z U)(xw:le G z X)
 (full:derives G(row F O Substitute[Zero;u;t;y]))
 (lhs:derives G(row V H Code[n;red A t u;l]))(rhs:derives G(row V H Code[n;y;r])):
 derives G(Evidence.packet X K z n(red A t u)y).
Proof.
 eapply(Parts.redex _ _ _ _ _ _ _ _ _ _ _ joint lhs);intros J f m s w body arg.
 pose proof(m _ observer)as src;pose proof(m _ old)as bank;pose proof(m _ dest)as out;rewrite model_rename in src,bank,out.
 pose proof(m _ joint)as M;pose proof(m _ recv)as N;rewrite TypingViews.model_ren in M,N.
 pose proof(m _ full)as c;pose proof(m _ lhs)as L;pose proof(m _ rhs)as Y;rewrite fact_rename in c,L,Y.
 cbn [map]in L;unfold red in L;rewrite !ArithmeticBinaryConstructors.binary_rename in L.
 pose proof(m _ fee)as paid;cbn [rename_formula]in paid;unfold Paid.limit in paid;rewrite ArithmeticTermTowerBounds.iterate_rename in paid.
 rewrite Evidence.moved;unfold red;rewrite !ArithmeticBinaryConstructors.binary_rename.
 exact(Signed.from_full J _ _ _ _ _ _ _ _ _ _ (rn f b)(rn f z)_ _ _ _ _ _ _ _ _
   src bank M out N(m _ wb)(m _ vb)paid(m _ uw)(m _ xw)c L body arg Y).
Qed.

Theorem at_source G (t:env)tags a p0 p1 p2 q A b lb u lu out l r z W R V H U P X K
 (c:=Rows.root a p0 p1 p2 q)(world:Agreement.trace G t tags)(cap:le G c(t 8))
 (guard:derives G(RuleGraph.guard(t 20)(t 21)RuleGraph.beta a))(four:derives G(Rows.ports(t 20)(t 21)a p0 p1 p2 q))
 (arg:derives G(tag(t 0)tags q u lu))(body:derives G(tag(t 0)tags p2 b lb))
 (right:Agreement.occurrence G t tags(a 0)(a 1)(a 13)out)
 (old:derives G(model W R(Succ W)))(joint:derives G(TypingProgram.model V R(Succ W)H))
 (dest:derives G(model U P(Succ U)))(recv:derives G(TypingProgram.model X P(Succ U)K))
 (wb:le G W(it 1280(t 0)))(vb:le G V(it 1280(t 0)))
 (digit:derives G(Clock.mark t c z))(uw:le G z U)(xw:le G z X)
 (lhs:derives G(row V H Code[a 2;red A b u;l]))(rhs:derives G(row V H Code[a 2;out;r])):
 derives G(Evidence.packet X K z(a 2)(red A b u)out).
Proof.
 pose(entry:=Agreement.entry _ _ _ world).
 pose(cut:=Cut.from_ports _ _ _ _ _ _ _ _ _ _ _ _ _ world cap guard four arg body right).
 eapply(signed _ _ _ _ _ _ _ _ _ _ _ (it 1280(t 0)) _ _ _ _ _ _ _ _
  (Resources.original _ _ (and_left _ _ _(and_right _ _ _ entry)))old joint dest recv wb vb _ uw xw cut lhs rhs).
 Unshelve. unfold Paid.limit;rewrite <-ArithmeticTermTowerBounds.iterate_add.
 exact(Clock.positive G t c 2304 z ltac:(vm_compute;lia) entry cap digit).
Qed.
Print Assumptions at_source.
