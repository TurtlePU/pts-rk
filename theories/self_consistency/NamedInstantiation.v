(** Reuse a proved closed program in a checked open template through ORIGINAL
    substitution. Named evaluation keeps large closed payloads symbolic. *)
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural.
From PTSrk.SelfConsistency Require Import NamedTemplates.
Module NamedInstantiation.
Import CommonCodes Core Structural.
Module NT := NamedTemplates.NamedTemplates.
Theorem instantiate_closed template x c C t A d :
 assemble template(x::nil)=Some t ->
 NT.evaluate(NT.substitute_named x c template)(NT.names nil)=Some d ->
 Typed ε c C -> Typed(ε & C)t(lift_closed A) -> Typed ε d A.
Proof.
 intros Et Ed Hc Ht.
 pose proof(Typing.substitution_lemma RankSorts c C t(lift_closed A)Ht Hc)as H.
 rewrite subst_closed,lift_closed_zero in H.
 pose proof(NT.evaluate_subst template x c t Et)as E.
 assert(F:NT.evaluate template(NT.singleton x c)=Some d).
 { rewrite(NT.evaluate_ext _ _ (NT.singleton x c)(NT.update(NT.names nil)x(lift_closed c))).
   - rewrite <-NT.evaluate_substitute_named;exact Ed.
   - intro y;unfold NT.singleton,NT.update,NT.names.
     rewrite lift_closed_zero;destruct(PeanoNat.Nat.eqb y x);reflexivity. }
 exact(eq_rect _ (fun z=>Typed ε z A) H _
   (f_equal(fun z=>match z with Some z=>z|None=>𝓤 0 end)(eq_trans(eq_sym E)F))).
Qed.
End NamedInstantiation.
Print Assumptions NamedInstantiation.instantiate_closed.
