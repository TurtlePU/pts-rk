From PTSrk.PTS Require Syntax.
Include PTSrk.PTS.Syntax.

Arguments rename_ext {L m n}.
Arguments replace_ext {L m n}.
Arguments rename_id {L n}.
Arguments rename_comp {L l m n}.
Arguments rename_replace {L l m n}.
Arguments replace_rename {L l m n}.
Arguments replace_var {L n}.
Arguments replace_replace {L l m n}.
Arguments rename_subst {L n t}.
Arguments replace_subst {L n t}.

(* Legacy developments use this tactic to close substitution identities. *)
Create Rewrite HintDb legacy_pts_syntax.
#[export] Hint Rewrite @rename_id @rename_comp @rename_replace @replace_rename
  @replace_var @replace_replace @rename_subst @replace_subst : legacy_pts_syntax.
Ltac syntax_simp ::=
  simpl; unfold shift, push, subst, subst_at; simpl;
  autorewrite with legacy_pts_syntax; auto.
