(** Exact agreement of a typed environment image and variable replacement
    in arbitrary finite tables. Both lookups are embedded into one freshly
    constructed raw table, so no comparison of the input carriers is needed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticDomainSyntax
 ArithmeticOrderDeductions ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticClauseFormula
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticArgumentPruning ArithmeticRawReplacementProgram
 ArithmeticHereditaryFacts ArithmeticHereditaryProgram ArithmeticFusedZeroFrameWitnesses
 ArithmeticOriginalModelExistence ArithmeticModelCarrier ArithmeticRawReplacementCarrier
 ArithmeticSharedEnvironmentCarrier ArithmeticRawReplacementFunctionLeaves.
Module ArithmeticWorkerBodyParallelImage.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDomainSyntax.ArithmeticDomainSyntax ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticFusedZeroFrameWitnesses.ArithmeticFusedZeroFrameWitnesses.

Definition choose G W A (next:forall K f,ArithmeticFusedZeroFrameWitnesses.move G K f->forall R T,
 derives K (model (rename_term f W) R (Succ (rename_term f W)))->
 derives K (ArithmeticRawReplacementProgram.model (rename_term f W) R (Succ (rename_term f W)) T (Succ (rename_term f W)))->
 derives K (rename_formula f A)):derives G A.
Proof.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G W (Succ W))|].
 unfold shift_formula. match goal with |-derives ?K _ =>
 eapply ex_elim;[exact (ArithmeticRawReplacementProgram.exists_model K (shift_term W) (Var 0) (Succ (shift_term W)) (Succ (shift_term W)))|] end.
 unfold shift_formula;rewrite rename_formula_comp.
 eapply (next _ (fun i=>S (S i)) _ (Var 1) (Var 0)).
 - apply under.
   match goal with |-derives (map _ (?A0::?G0)) _=>
    pose proof (renaming _ _ S (and_right _ _ _ (here G0 A0))) as D;
    rewrite model_rename in D;exact D || (unfold shift_term in D;rewrite ?rename_term_comp in D;exact D) end.
 - rewrite <-(rename_term_comp W S S). eapply and_right;apply here.
Unshelve.
 intros X H;apply under.
 match goal with |-derives (map _ (?A0::?G0)) _ =>
 pose proof (renaming _ _ S H) as D;pose proof (renaming _ _ S (under _ A0 _ D)) as I;
 rewrite rename_formula_comp in I;exact I end.
Defined.

Local Ltac summand :=
 first [apply reflexive | match goal with |-derives _ (Le _ (Add ?l ?r)) =>
   first [eapply transitive with (t:=l);[summand|apply ArithmeticAdditionCancellation.extend_right]
    |eapply transitive with (t:=r);[summand|apply ArithmeticDigitBounds.extend_left]] end].
Definition agree G P S C R J U B L V T n E a i v F
 (MP:derives G (model P S (Succ P)))
 (MC:derives G (model C R (Succ C)))
 (MU:derives G (ArithmeticHereditaryFacts.model J R (Succ C) U (Succ J)))
 (MB:derives G (model B L (Succ B)))
 (MT:derives G (ArithmeticRawReplacementProgram.model V L (Succ B) T (Succ V)))
 (NI:derives G (fact S (Succ P) Natural [a;i]))
 (GET:derives G (ArithmeticHereditaryFacts.fact U (Succ J) ArithmeticHereditaryProgram.EnvGet [E;i;v]))
 (RAW:derives G (ArithmeticRawReplacementProgram.fact T (Succ V) ArithmeticRawReplacementProgram.Replace [n;E;unary TVar a;F])) :
 derives G (Eq v F).
Proof.
 pose (W:=Add (Add P C) (Add J (Add B V))).
 eapply (choose G W);intros K f m R0 T0 MO M0.
 pose proof (m _ MP) as mp;rewrite model_rename in mp.
 pose proof (m _ MC) as mc;rewrite model_rename in mc.
 pose proof (m _ MU) as mu;rewrite ArithmeticHereditaryFacts.model_rename in mu.
 pose proof (m _ MB) as mb;rewrite model_rename in mb.
 pose proof (m _ MT) as mt;rewrite ArithmeticRawReplacementProgram.model_rename in mt.
 pose proof (m _ NI) as ni;rewrite fact_rename in ni;cbn [map] in ni.
 pose proof (m _ GET) as get;rewrite ArithmeticHereditaryFacts.fact_rename in get;cbn [map] in get.
 pose proof (m _ RAW) as raw;rewrite ArithmeticRawReplacementProgram.fact_rename in raw;cbn [map] in raw;rewrite unary_rename in raw.
 eapply (ArithmeticRawReplacementFunctionLeaves.variable_value K _ _ R0 T0 (rename_term f n) (rename_term f E) (rename_term f a) (rename_term f i));[exact MO|exact M0| | |].
 - eapply (ArithmeticModelCarrier.original_fact K (rename_term f P) _);[unfold W;cbn [rename_term];summand|exact mp|exact MO|exact ni].
 - eapply (ArithmeticSharedEnvironmentCarrier.get_to_raw K (rename_term f J) (rename_term f W) (rename_term f C) (rename_term f W));[unfold W;cbn [rename_term];summand|unfold W;cbn [rename_term];summand|exact mc|exact MO|exact mu|exact M0|exact get].
 - eapply (ArithmeticRawReplacementCarrier.two_model_fact K (rename_term f V) (rename_term f W) (rename_term f B) (rename_term f W));[unfold W;cbn [rename_term];summand|unfold W;cbn [rename_term];summand|exact mb|exact MO|exact mt|exact M0|exact raw].
Defined.
End ArithmeticWorkerBodyParallelImage.
Print Assumptions ArithmeticWorkerBodyParallelImage.agree.
