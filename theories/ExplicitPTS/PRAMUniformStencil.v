From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetBatch PRAMStencil PRAMStencilScript PRAMWireGrade PRAMGeneratorMachine PRAMScriptCost
 PRAMStencilBudget PRAMStencilRun PRAMGeneratorRates RAMScalarKernel RAMScalarAvailable RAMStencilGrade RAMScalarFunding RAMStencilFunding.
Import ListNotations.
(** Each template determines one finite controller. Its transition and
    active-pair budgets are polynomial in the maximum narrow input or
    binary length of a wide input. *)
Theorem generated flags q:linear q=true->concrete q=true->graded flags q=true->
 exists budget:nat->nat, polynomial budget /\ forall K f,length f<=length flags->fields flags K f->
 @executes RAMScalarKernel.machine (emit q) (environment f []) (build q f []) (budget K).
Proof.
 intros L C G;destruct(funding q flags G) as [F [PF Ready]].
 exists(fun k=>effort q (F k) (environment_bound (length flags) k));split.
 - apply effort_rate;[exact PF|unfold environment_bound;closepolys].
 - intros k f Len Fits;eapply (generator _ RAMScalarAvailable.available);auto using Forall.
   apply (frame_bound f flags k);assumption.
Qed.
