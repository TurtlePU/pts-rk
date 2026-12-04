(** Local syntax-directed evaluation of EA terms with explicit model witnesses. *)
From Hw Require Import Syntax EARelationalSemantics EARelationalModelLaws EANativeCodingSyntax.

(** Syntax-directed; each recursive branch removes a lift or constructor.
    eassumption only finds an explicit graph witness in the local context. *)
Ltac enc_eval A :=
  first [ eassumption
        | apply er_var_eval; exact A
        | match goal with
          | |- er_term_denote ?M (er_extend ?M ?x ?rho) (ren_term S ?t) ?v =>
            apply (proj2 (enc_term_lift M rho t x v)); enc_eval A
          end
        | eapply er_fn1_eval; [enc_eval A | eassumption]
        | eapply er_fn2_eval; [enc_eval A | enc_eval A | eassumption] ].
