(** Clause preservation in the original arithmetic program syntax. A clause
    law is an explicit universally quantified arithmetic formula, to be proved
    by the eventual concrete invariant. No source-rule preservation is assumed
    by an axiom of the calculus. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticLogicalDeductions ArithmeticTraceSyntax ArithmeticHornProofs ArithmeticClauseFormula
  ArithmeticDomainDeductions ArithmeticRowValidity ArithmeticEarlierValidity ArithmeticQuantifierBlocks.
Module ArithmeticClauseInvariant.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticTraceSyntax.ArithmeticTraceSyntax ArithmeticHornProofs.ArithmeticHornProofs
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticRowValidity.ArithmeticRowValidity ArithmeticEarlierValidity.ArithmeticEarlierValidity
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.
Fixpoint formulas xs:=match xs with []=>Eq Zero Zero|A::xs=>And A (formulas xs) end.
Definition values I xs:=formulas (map (fun t=>inst t I) xs).
Definition tests c:=functional (conjunction (map constraint_formula (guards c))).
Definition local_law I c:=Imp (tests c) (Imp (values I (premises c)) (inst (head c) I)).
Definition parameters n I:=rename_formula (lift_rename (fun i=>n+i)) I.
Definition clause_law I c:=alls (local_count c) (local_law (parameters (local_count c) I) c).
Definition program_law I P:=formulas (map (clause_law I) P).
Definition values_from_earlier xs : forall G I T b i,
  derives G (prior I T b i)->
  derives G (functional (conjunction (map (earlier T b i) xs)))->derives G (values I xs).
Proof.
  induction xs as [|t xs IH];intros G I T b i H K.
  - apply eq_reflexivity.
  - apply and_intro.
    + eapply use_earlier;[exact H|eapply and_left;exact K].
    + eapply IH;[exact H|eapply and_right;exact K].
Defined.
Definition body_apply G I c T b i (HP:derives G (prior I T b i))
  (HL:derives G (local_law I c)) (HB:derives G (functional (clause_body c T b i))) :
  derives G (valid I T b i).
Proof.
  eapply introduce;[eapply and_left;exact HB|].
  eapply imp_elim.
  - eapply imp_elim;[exact HL|eapply and_left;eapply and_right;exact HB].
  - eapply values_from_earlier;[exact HP|eapply and_right;eapply and_right;exact HB].
Defined.
Definition clause_apply G I c T b i (HP:derives G (prior I T b i))
  (HL:derives G (clause_law I c)) (HC:derives G (functional (clause_formula c T b i))) :
  derives G (valid I T b i).
Proof.
  pose proof (fresh_block (local_count c) G _ HL) as Hlaw.
  pose proof (renaming G _ (fun j=>local_count c+j) HP) as Hprior.
  rewrite prior_rename in Hprior.
  unfold clause_formula in HC;rewrite literal_exists in HC.
  eapply eliminate_block;[|exact HC].
  unfold raise;rewrite valid_rename.
  eapply body_apply;[apply under;exact Hprior|apply under;exact Hlaw|apply here].
Defined.
Definition program_apply P : forall G I T b i,
  derives G (prior I T b i)->derives G (program_law I P)->
  derives G (functional (program_formula P T b i))->derives G (valid I T b i).
Proof.
  induction P as [|c P IH];intros G I T b i HP HL HC.
  - apply false_elim;exact HC.
  - eapply or_elim;[exact HC| |].
    + eapply clause_apply;[apply under;exact HP|apply under;eapply and_left;exact HL|apply here].
    + eapply IH;[apply under;exact HP|apply under;eapply and_right;exact HL|apply here].
Defined.
End ArithmeticClauseInvariant.
Print Assumptions ArithmeticClauseInvariant.clause_apply.
Print Assumptions ArithmeticClauseInvariant.program_apply.
