(** Scope heads for readback intermediates are bounded by their original
    fact fields. Equality transport preserves the literal target query. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallSyntax
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticNormalizedProgram ArithmeticBinaryConstructors ArithmeticStructuralCallBounds ArithmeticReadbackScopeSyntax.
Module ArithmeticReadbackScopeBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds
  ArithmeticReadbackScopeSyntax.ArithmeticReadbackScopeSyntax.
Definition equal_bound G W n k a t (EN:derives G (Eq n k)) (ET:derives G (Eq a t))
  (HB:derives G (Le (invoke Scope [k;t]) W)) : derives G (Le (invoke Scope [n;a]) W).
Proof.
  eapply left_equality;[apply symmetry;apply call_equal|exact HB].
  split;[exact EN|split;[exact ET|exact tt]].
Defined.
Definition endpoint_equal G out t v a b (HT:derives G (Eq t a)) (HV:derives G (Eq v b)) :
  derives G (Eq (endpoint out t v) (endpoint out a b)).
Proof. destruct out;assumption. Defined.
Lemma endpoint_binary out tag a b x y : endpoint out (binary tag a b) (binary tag x y)=
  binary tag (endpoint out a x) (endpoint out b y).
Proof. destruct out;reflexivity. Qed.
Lemma endpoint_same out t : endpoint out t t=t.
Proof. destruct out;reflexivity. Qed.
Definition limit B V:=Add B (invoke Scope [V;V]).
Lemma limit_rename B V f : rename_term f (limit B V)=limit (rename_term f B) (rename_term f V).
Proof. unfold limit;cbn [rename_term];rewrite invoke_rename;reflexivity. Qed.
Lemma limit_subst B V s : subst_term s (limit B V)=limit (subst_term s B) (subst_term s V).
Proof. unfold limit;cbn [subst_term];rewrite invoke_subst;reflexivity. Qed.
Definition source_capacity G B V W (HC:derives G (Le (limit B V) W)) : derives G (Le B W).
Proof. eapply transitive;[apply extend_right|exact HC]. Defined.
Definition field_head G B V W n t (HC:derives G (Le (limit B V) W))
  (HN:derives G (Le n V)) (HT:derives G (Le t V)) : derives G (Le (invoke Scope [n;t]) W).
Proof.
  eapply transitive;[|exact HC]. eapply transitive;[|apply extend_left].
  apply pair_monotone;[apply reflexive|apply pair_monotone;[exact HN|apply pair_monotone;[exact HT|apply reflexive]]].
Defined.
Definition fact_head G q out B V W T n t d v (HC:derives G (Le (limit B V) W))
  (HF:derives G (fact T (Succ V) (ArithmeticNormalizedProgram.slot (operation q)) [n;t;d;v])) :
  derives G (Le (invoke Scope [n;endpoint out t v]) W).
Proof.
  eapply field_head;[exact HC|apply reflects;exact (field_bound G T (Succ V) (ArithmeticNormalizedProgram.slot (operation q)) [n;t;d;v] 0 HF)|].
  destruct out;apply reflects;first [exact (field_bound G T (Succ V) (ArithmeticNormalizedProgram.slot (operation q)) [n;t;d;v] 3 HF)|
    exact (field_bound G T (Succ V) (ArithmeticNormalizedProgram.slot (operation q)) [n;t;d;v] 1 HF)].
Defined.
End ArithmeticReadbackScopeBounds.
Print Assumptions ArithmeticReadbackScopeBounds.fact_head.
