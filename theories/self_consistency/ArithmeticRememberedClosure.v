(** A truth-table induction candidate retaining original membership is
    included in the original relation. Positive closure then reconstructs the
    original head before the concrete induction conclusion is installed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax
  ArithmeticFiniteComprehension ArithmeticFiniteSets ArithmeticFiniteSetActions ArithmeticPositiveSyntax
  ArithmeticPositiveMonotonicity ArithmeticPositiveClosureSyntax ArithmeticRememberedInvariant.
Module ArithmeticRememberedClosure.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticFiniteComprehension.ArithmeticFiniteComprehension
  ArithmeticFiniteSets.ArithmeticFiniteSets ArithmeticFiniteSetActions.ArithmeticFiniteSetActions
  ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveMonotonicity.ArithmeticPositiveMonotonicity
  ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax ArithmeticRememberedInvariant.ArithmeticRememberedInvariant.
Definition included G T I Q n (HR:derives G (realizes (remember T I) Q n)) :
  derives G (ArithmeticPositiveMonotonicity.included Q T n).
Proof.
  pose proof (fresh_all G _ HR) as Hreal.
  apply all_intro,imp_intro,imp_intro,imp_intro.
  eapply and_left;eapply forward.
  - eapply imp_elim;[eapply imp_elim;[relax Hreal|apply under,under,here]|apply under,here].
  - apply here.
Defined.
Definition original_head G p T I Q n x (HC:derives G (closed p T n))
  (HR:derives G (realizes (remember T I) Q n)) (HB:derives G (Le (Succ x) n))
  (HF:derives G (formula_of (substitute (replace_zero x) p) Q n)) : derives G (member T x).
Proof.
  eapply imp_elim;[exact (use_closed G p T n x HC HB)|].
  eapply ArithmeticPositiveMonotonicity.monotone;[exact (included G T I Q n HR)|exact HF].
Defined.
Definition install G p T I Q n x (HC:derives G (closed p T n))
  (HR:derives G (realizes (remember T I) Q n)) (HB:derives G (Le (Succ x) n))
  (HF:derives G (formula_of (substitute (replace_zero x) p) Q n))
  (HI:derives G (inst x I)) : derives G (member Q x).
Proof.
  pose proof (use_member G _ Q n x HR HB) as HE;rewrite remember_inst in HE.
  eapply backward;[exact HE|apply and_intro;[exact (original_head G p T I Q n x HC HR HB HF)|exact HI]].
Defined.
End ArithmeticRememberedClosure.
Print Assumptions ArithmeticRememberedClosure.included.
Print Assumptions ArithmeticRememberedClosure.original_head.
Print Assumptions ArithmeticRememberedClosure.install.
