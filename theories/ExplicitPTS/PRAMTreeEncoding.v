From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMCode RAMScope RAMLayout RAMPlacement RAMFileLayout RAMFrameLanes RAMScopeFields RAMScopeLanes
 Paths Judgment CompactMachine CompactScope CompactRecords TreePlan TreeSpine TreeEncoding TreeOffsets TreeScopeInput TreeFramed TreeScopeBanks TreeCount.
Import ListNotations.

Lemma local_lexical {g} (e:explicit g):lexical_code (RAMCode.local_code e).
Proof. induction e;cbn [RAMCode.local_code lexical_code RAMCode.local_index];auto. Qed.
Lemma local_context {g} (G:Judgment.context g):lexical_context (local_decls G) /\length (forward (local_decls G))=g.
Proof. induction G;cbn [local_decls lexical_context forward length];[auto|destruct IHG as [Lex Size]];
 rewrite length_app;cbn [length];split;[auto using local_lexical|lia]. Qed.
Lemma local_scope Q:let q:=local_claim Q in let xs:=emit 0 (scratch q) [] in let h:=length (forward (declarations q)) in
 TreeScopeBanks.flag xs h=true.
Proof.
 intros q xs h;destruct Q as [g G e T];destruct (local_context G) as [Ctx N];
 assert (L:lexical (Claim q)) by (split;[exact Ctx|apply local_lexical]).
 unfold xs,h;rewrite (tree_scope q L);unfold valid;cbn [q local_claim declarations RAMCode.proof target];
 rewrite N,scope_raw,andb_true_r;apply (scope_nested _ _ G eq_refl),scope_local.
Qed.
Lemma claim_rows xs Q:RAMScope.represents xs Q->xs=emit 0 (original (local_claim Q)) [].
Proof.
 intros [F Spelling];pose proof (shaped (local_claim Q)) as [K Shape];apply canonical_input;[exact Shape|rewrite K;now apply framing_exact|];
 now rewrite claim_is_local.
Qed.
Lemma claim_from_scope xs q:framed claim xs=true->lexical (Claim q)->xs=emit 0 (original q) []->
 TreeScopeBanks.flag (emit 0 (scratch q) []) (length (forward (declarations q)))=true->exists Q,RAMScope.represents xs Q.
Proof.
 intros F Lex Rows Live;rewrite (tree_scope q Lex) in Live;
 destruct (scoped_original q Lex Live) as [Q [_ Form]];exists Q;split;[now apply framing_exact|];rewrite Rows,emitted_tags,Form;reflexivity.
Qed.
