(** The two contexts used by the original Bottom have only sort-valued
    lookups. Inverting the actual lookup model suffices at every table size. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHornCases
  ArithmeticClauseArguments ArithmeticLookupCases ArithmeticLookupViews ArithmeticOperationLeaves.
Module ArithmeticBottomContexts.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHornCases.ArithmeticHornCases.
Definition sort0:=unary TSort (nc 0).
Definition variable0:=unary TVar (nc 0).
Definition bottom:=binary TPi sort0 variable0.
Definition local_context (extended:bool):=if extended then binary GExtend (atom GEmpty) sort0 else atom GEmpty.

Local Definition empty_branch G step W R i u :
 branch (ArithmeticLookupCases.clause step) G W R (Succ W) (invoke Lookup [atom GEmpty;i;u]) Bot.
Proof.
 unfold branch.
 match goal with |-derives ?C _=>
   pose proof (ArithmeticClauseArguments.argument C (ArithmeticLookupCases.clause step) R (Succ W)
     Lookup [binary GExtend (Var 0) (Var 1);ArithmeticLookupCases.index step;ArithmeticLookupCases.output step]
     [atom GEmpty;i;u] 0 (ArithmeticLookupCases.head_exact step) (here _ _)) as E end.
 eapply (unary_small _ GExtend _ (tag_number GEmpty));[cbv;lia|].
 exact E.
Defined.
Definition empty_absent G W R i u (HM:derives G (model W R (Succ W)))
 (HF:derives G (fact R (Succ W) Lookup [atom GEmpty;i;u])) : derives G Bot.
Proof.
 eapply checker;[|exact HM|eapply and_left;exact HF|eapply and_right;exact HF].
 change (branches [lookup_zero;lookup_successor] G W R (Succ W) (invoke Lookup [atom GEmpty;i;u]) Bot).
 split;[exact (empty_branch G false W R i u)|split;[exact (empty_branch G true W R i u)|exact tt]].
Defined.
Definition lookup_sort G mode W R i u (HM:derives G (model W R (Succ W)))
 (HF:derives G (fact R (Succ W) Lookup [local_context mode;i;u])) : derives G (Eq u sort0).
Proof.
 destruct mode;[|apply false_elim;eapply empty_absent;eassumption].
 pose proof (ArithmeticLookupViews.lookup_view G W R (atom GEmpty) sort0 i u HM HF) as H.
 eapply or_elim;[exact H| |].
 - eapply ArithmeticOperationLeaves.shift_sort_value;[apply under;exact HM|eapply and_right;apply here].
 - apply false_elim.
   match goal with |-derives (?F::G) _=>pose proof (push 2 W (F::G) _ (under G F _ HM)) as M end;unfold raise in M;rewrite model_rename in M.
   match goal with |-derives (?F::G) _=>pose proof (here G F) as HS end.
   unfold ArithmeticLookupViews.successor_view in HS; eapply eliminate;[|exact HS].
   eapply empty_absent;[apply under;exact M|eapply and_left;eapply and_right;apply here].
Defined.
End ArithmeticBottomContexts.
Print Assumptions ArithmeticBottomContexts.empty_absent.
Print Assumptions ArithmeticBottomContexts.lookup_sort.
