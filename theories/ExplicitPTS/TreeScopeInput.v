From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput RAMCode RAMScope RAMScopeFields ClosedTarget MarkedCursor CompactMachine CompactScope
 CompactRecords TreeEncoding TreeFramed TreeSpine.
Import ListNotations.

Ltac decide_fields:=repeat match goal with
 | |-context[scoped_code ?g ?h ?t]=>destruct (scoped_code g h t)
 | |-context[scoped_tree ?g ?h ?t]=>destruct (scoped_tree g h t)
 | |-context[scoped_path ?g ?h ?t]=>destruct (scoped_path g h t)
 | |-context[forallb ?f ?ts]=>destruct (forallb f ts)
 end;repeat match goal with |-context[?i<?0]=>rewrite (proj2 (Nat.ltb_ge i 0) ltac:(lia)) end;repeat match goal with |-context[?i <? ?j]=>destruct (i<?j) end;reflexivity.
Lemma raw_checked t:forall h,word_raw h (CompactRecords.raw_node t)=if scoped_tree 0 h t then Some t else None.
Proof. induction t;intros;try destruct o;cbn [word_raw CompactRecords.raw_node scoped_tree scoped_name under];rewrite ?IHt1,?IHt2;
 decide_fields. Qed.
Lemma steps_checked ts:forall h,word_steps h (arrows_node ts)=
 if forallb (fun v=>scoped_tree 0 h (snd v)) ts then Some ts else None.
Proof. induction ts as [|[p t] ts IH];intros;cbn [word_steps arrows_node forallb snd];rewrite ?raw_checked,?IH;decide_fields. Qed.
Lemma path_checked p h:word_path h (trail_node p)=if scoped_path 0 h p then Some p else None.
Proof. destruct p;unfold scoped_path,word_path,trail_node;cbn [fst snd];rewrite raw_checked,steps_checked;decide_fields. Qed.
Lemma proof_checked c:lexical_code c->forall h,word_code h (proof_node c)=if scoped_code 0 h c then Some c else None.
Proof.
 induction c;intros L h;cbn [lexical_code] in L;try match type of L with _ /\ _=>destruct L end;try destruct name;try contradiction;
 cbn [word_code proof_node scoped_code scoped_name];rewrite ?IHc1,?IHc2,?IHc,?raw_checked,?path_checked by assumption;
 try solve [decide_fields]. all: repeat match goal with |-context[?i<?0]=>rewrite (proj2 (Nat.ltb_ge i 0) ltac:(lia)) end;reflexivity.
Qed.
Fixpoint valid_decls d:=match d with vacant=>true|add ds c=>valid_decls ds &&scoped_code 0 (length (forward ds)) c end.
Lemma context_checked d:lexical_context d->word_context (original_context d)=
 if valid_decls d then Some (length (forward d),d) else None.
Proof. induction d;intros L;[reflexivity|destruct L as [L A]];cbn [valid_decls forward original_context word_context];rewrite IHd,length_app by auto.
 destruct (valid_decls d);cbn [fst snd andb length];rewrite ?(proof_checked _ A);destruct (scoped_code 0 (length (forward d)) a);now rewrite ?Nat.add_1_r. Qed.
Lemma nest_append xs ys e:nest (xs++ys) e=nest xs (nest ys e).
Proof. induction xs;cbn [nest app];congruence. Qed.
Lemma telescope_checked d:forall e,scoped_code 0 0 (nest (forward d) e)=valid_decls d &&scoped_code 0 (length (forward d)) e.
Proof. induction d;intros;[reflexivity|cbn [forward valid_decls];rewrite nest_append,IHd,length_app;cbn [scoped_code nest length];now rewrite Nat.add_1_r,andb_assoc]. Qed.
Definition valid q:=let d:=declarations q in scoped_code 0 0 (nest (forward d) (RAMCode.proof q)) &&
 scoped_tree 0 (length (forward d)) (target q).
Definition normalized q:=let d:=declarations q in request (length (forward d)) d (RAMCode.proof q) (target q).
Theorem claim_checked q:lexical (Claim q)->word_claim (original q)=if valid q then Some (normalized q) else None.
Proof. intros [D E];unfold original,valid,normalized;cbn [word_claim];rewrite (context_checked _ D),telescope_checked;
 destruct (valid_decls (declarations q));cbn [andb fst snd];rewrite ?(proof_checked _ E),?raw_checked;decide_fields. Qed.
Theorem scoped_original q:lexical (Claim q)->valid q=true->exists Q,local_claim Q=normalized q /\RAMScope.claim_node Q=original q.
Proof.
 intros L V;pose proof (claim_checked q L) as D;rewrite V,claim_word_exact in D.
 destruct (claim_at (original q)) as [Q|] eqn:C;[|discriminate];exists Q;split;[now injection D|now apply claim_sound].
Qed.
