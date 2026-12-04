(** Re-serialize the actual transformed prefix without comparing its donor
    model width to either destination. *)
From Stdlib Require Import List Lia.
From SourceInduction Require OriginalPackets.
From PTSrk.SelfConsistency Require Import ArithmeticContextSerialization ArithmeticFusedContextRecovery
 ArithmeticSerializationBounds ArithmeticTermTowerBounds ArithmeticModelCarrier ArithmeticCallSyntax.
From ManuscriptFaithfulReceiver Require Schedule.
From ManuscriptPassPreservation Require VariablePremises.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptCompactContext Require Support Recovery.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W P:=(fact P(Succ W)).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation rn:=rename_term.
Theorem code G z B R n D W P (source:derives G(model B R(Succ B)))(dest:derives G(model W P(Succ W)))
 (nfit:le G n z)(dfit:le G D z)(room:le G(Schedule.fee z)W)(ctx:derives G(row B R Context[n;D])):
 derives G(row W P Code[D]).
Proof.
 pose(fee:=Schedule.context_budget _ _ _ _ nfit dfit).
 pose proof(Workspace.pay G(ArithmeticSerializationBounds.limit(Var 0))(fun _=>Schedule.board z)
  (Schedule.board z)ltac:(vm_compute;lia)(fun _=>reflexive _ _))as serial.
 rewrite ArithmeticSerializationBounds.limit_subst in serial;pose(upper:=transitive _ _ _ _ serial room).
 eapply(OriginalPackets.at_model G(Schedule.board z));intros J f S m _ small;rewrite fact_rename.
 pose proof(m _ source)as src;pose proof(m _ dest)as dst;rewrite model_rename in src,dst.
 pose proof(m _ ctx)as old;rewrite fact_rename in old;cbn [map]in old.
 pose proof(m _ fee)as bounds;cbn [rename_formula]in bounds;rewrite ArithmeticFusedContextRecovery.capacity_rename,ArithmeticCallSyntax.invoke_rename in bounds.
 pose proof(m _ upper)as paid;cbn [rename_formula]in paid;rewrite ArithmeticSerializationBounds.limit_rename in paid.
 pose(here_ctx:=ArithmeticFusedContextRecovery.recover J _ _ _ _ _ _ _ src small bounds old(reflexive _ _)).
 exact(ArithmeticContextSerialization.context_code _ _ _ _ _ _ _ small dst paid here_ctx).
Qed.
Theorem from_wf G z U R S H W P V K n D E
 (source:derives G(model U R(Succ U)))(typed:derives G(TypingProgram.model S R(Succ U)H))
 (dest:derives G(model W P(Succ W)))(six:derives G(TypingProgram.model V P(Succ W)K))
 (nfit:le G n z)(dfit:le G D z)(efit:le G E z)(rw:le G(Schedule.fee z)W)(sw:le G(Schedule.fee z)V)
 (prefix:derives G(VariablePremises.wf S H n D E)):
 derives G(row W P Code[D]).
Proof.
 pose(ctx:=Recovery.original G S H U R W P V K z n D E source typed dest six
 (Schedule.below _ _ _ 320 rw ltac:(lia))(Schedule.below _ _ _ 320 sw ltac:(lia))nfit dfit efit prefix).
 exact(code G z W P n D W P dest dest nfit dfit rw ctx).
Qed.
Print Assumptions code.
Print Assumptions from_wf.
