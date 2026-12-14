(** Open weakening once and pass its actual proof number to the reachable
    body request, including the three component substitutions. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticBinaryConstructors.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptProbeTelescope Require TypingInduction.
From ManuscriptArithmeticTyping Require Import TypingViews TypingProgram.
From ManuscriptOperandWeakening Require Result.
From ManuscriptCompactBinder Require Branch.
From ManuscriptDeletionWalk Require Import Invariant Services Rules Abstraction Binder AbstractionView LambdaRule.
From ManuscriptReachAbstraction Require Step.
From ManuscriptReachInduction Require State.
From ManuscriptRetainedEntry Require View.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation st:=Abstraction.state.
Theorem open_child G p a w t Z (data:LambdaRule.packet G p a w)
 (sh:derives G(shapes a w t))(wr:derives G(wires p a w t))(ph:derives G(shifts p a w t))
 (ty:derives G(View.type_shift p w t))
 (ctx:derives G(frame p(body_row a)(st a w t)))(raised:derives G(lifted p a w t))
 (guard:Step.covered State.formula G p a w t)
 (vis:forall i,i<14->i<>9->derives G(Le(st a w t i)(p 25)))
 (go:View.receive G p a w Z):derives G Z.
Proof.
 eapply(Result.open_proof _ _ _ _ _ _ _ _ _ _ _ _ _ _ raised);intros J f m q sq op.
 pose(pp:=act f p);pose(aa:=act f a);pose(ww:=act f w);pose(tt:=witness(act f t)q).
 destruct(LambdaRule.move _ _ _ _ _ _ m data)as [[[[env0 par]rank]old]fits].
 pose proof(m _ sh)as v;rewrite shapes_ren in v.
 pose proof(m _ wr)as wire;rewrite wires_ren in wire.
 pose proof(m _ ph)as phys;rewrite Branch.physical_ren in phys.
 pose proof(m _ ty)as classifier;unfold View.type_shift,LookupBanks.rows in classifier;rewrite fact_rename in classifier.
 assert(F:derives J(frame pp(body_row aa)(st aa ww tt))).
 { pose proof(m _ ctx)as z;rewrite frame_ren in z;unfold frame,mapped in z;repeat rewrite state_ren in z.
   unfold body_row,child_fields,TypingInduction.regs in z;cbn[nth]in z;unfold TypingProgram.extend in z;rewrite !ArithmeticBinaryConstructors.binary_rename in z;exact z. }
 unfold TypingProgram.extend in op;rewrite !ArithmeticBinaryConstructors.binary_rename in op.
 apply(go J f m tt);constructor;[exact v|exact wire|exact phys|exact classifier|exact sq| |exact(guard J f m q sq)|].
 - exact(Binder.body_input J pp aa ww tt env0(and_left _ _ _ par)v rank wire F op).
 - intros i hi neq;pose proof(m _ (vis i hi neq))as h;cbn[rename_formula]in h;rewrite state_ren in h.
   destruct i as [|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]];try lia;exact h.
Qed.
Print Assumptions open_child.
