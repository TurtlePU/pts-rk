(** Allocate all three private tables and deliver a paid written proof in
    the caller's specified six model. Each input raw row can have its own table. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptSignedSubstitution Require Export Allocate Receipt.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation rn:=rename_term.
Theorem with_bank G v O H W0 R0 W R V K z Z
 (raw0:derives G(raw W0 R0))(six0:derives G(TypingProgram.model O R0(Succ W0)H))
 (raw1:derives G(raw W R))(six1:derives G(TypingProgram.model V R(Succ W)K))
 (ow:derives G(Le O v))(rw:derives G(Le W0 v))(operand:derives G(Le z v))
 (raw_room:derives G(Le(it 1280 v)W))(six_room:derives G(Le(it 1536 v)V))
 (go:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall P S D,
 derives J(setup(params(rn f v)(rn f O)(rn f H)(rn f W0)(rn f R0)P S(rn f W)(rn f R)(rn f V)(rn f K)(it 1536(rn f v))D(rn f z)Zero))->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(services G v(it 1536 v));intros J f m P S D U C Trace;apply(go J f m P S D).
 apply Window.funded.
   - pose proof(m _ raw0)as h;unfold raw in h;rewrite model_rename in h;exact h.
   - pose proof(m _ six0)as h;rewrite TypingViews.model_ren in h;exact h.
   - exact U.
   - exact C.
   - pose proof(m _ raw1)as h;unfold raw in h;rewrite model_rename in h;exact h.
   - pose proof(m _ six1)as h;rewrite TypingViews.model_ren in h;exact h.
   - rewrite ArithmeticTermTowerBounds.iterate_rename in Trace;exact Trace.
   - exact(m _ ow).
   - exact(m _ rw).
   - exact(m _ operand).
   - apply zero.
   - pose proof(m _ raw_room)as h;cbn[rename_formula]in h;rewrite ArithmeticTermTowerBounds.iterate_rename in h;exact h.
   - pose proof(m _ six_room)as h;cbn[rename_formula]in h;rewrite ArithmeticTermTowerBounds.iterate_rename in h;exact h.
   - apply reflexive.
Qed.
Print Assumptions with_bank.
