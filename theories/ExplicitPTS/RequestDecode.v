From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMFrameLanes CompactViews ParallelJudgments RecordRequests FileBindings
 PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMMatrix PRAMWords RequestSlots RequestSources RequestFormat RequestLayout.
Import ListNotations.

Definition regular r:=match r with
 |Some (type_test _ inline_field (single (raw_at _)))|Some (type_test _ inline_field (virtual_product (raw_at _) (raw_at _)))
 |Some (type_test _ (statement_field _) (single (raw_at _)))|Some (equality (erased_at _) (raw_at _))=>True
 |Some (type_test _ _ _)|Some (equality _ _)=>False|_=>True end.
Lemma regular_node xs D p k:regular (nth_error (at_node xs D p) k).
Proof. unfold at_node;destruct (tag_at xs p) as [t|];try destruct t;try destruct (is_pi _ _);
 destruct k as [|[|[|[|k]]]];cbn [nth_error regular];auto;destruct k;exact I. Qed.
Lemma regular_row mode xs k h b sp i:regular (row mode xs k h b sp i).
Proof. unfold row;destruct mode;repeat match goal with |-context[if ?c then _ else _]=>destruct c end;
 cbn [regular];first [exact I|apply regular_node]. Qed.
Definition register a:=match a with action=>310|subject=>311|pair=>312|first=>313|second=>314 end.
Definition stages_row (s:store) i r:=forall a,s (register a) i=field (fun n=>n) a (describe r).
Definition view_register a:=match a with RequestSources.kind=>316|RequestSources.left=>317|RequestSources.right=>318 end.
Definition views xs h (s:store) i:=forall a,s (view_register a) i=view_word xs a (RecordRequests.source xs (file_indices xs h) (s 311 i)).
Definition eq_op k:=eq (cell 310) (lit k).
Definition any a b:=add a b.
Definition result n a:=let op:=cell 310 in let p:=cell 311 in let t:=cell 313 in let z:=lit 0 in
 let uses:=any (eq_op 2) (any (eq_op 3) (eq_op 4)) in let arg:=any (eq_op 3) (any (eq_op 4) (eq_op 5)) in
 match a with
 |operation=>choose (eq_op 5) (lit 3) (choose (eq_op 4) (choose (sameTag p (eUse 0)) (lit 5) (lit 4)) op)
 |shape=>choose uses (cell 316) (eq_op 5)
 |source1=>choose (eq_op 6) p (choose (eq_op 5) (RequestSources.erased n (load 63 (lit 0)) p) (choose uses (cell 317) z))
 |source2=>choose (eq_op 6) t (choose uses (cell 318) z)
 |paired=>cell 312|target1=>choose arg (RequestSources.raw n t) z
 |target2=>choose (cell 312) (RequestSources.raw n (cell 314)) z|owner=>cell 315 end.
Lemma operations s i k:value s i (eq_op k)=Nat.b2n (s 310 i=?k).
Proof. reflexivity. Qed.
Theorem decode_row xs h s i p r a:ports xs h s (load 63 (lit 0))->regular r->stages_row s i r->
 s 315 i=p->views xs h s i->value s i (result (length xs) a)=word xs (file_indices xs h) p r a.
Proof.
 intros M R S P V;pose proof (decoding _ _ _ _ M) as B.
 pose proof (S action) as Ac;pose proof (S subject) as Su;pose proof (S pair) as Pa;pose proof (S first) as F;pose proof (S second) as W;
 cbn [register] in Ac,Su,Pa,F,W.
 pose proof (V RequestSources.kind) as K;pose proof (V RequestSources.left) as L;pose proof (V RequestSources.right) as H;
 cbn [view_register] in K,L,H;rewrite Su in K,L,H.
 destruct a;unfold result;rewrite ?choose_value,?choose_value,?choose_value,?(tag_value _ _ _ _ _ _ B),?(raw_code _ _ _ _ _ B),?(erased_code _ _ _ _ _ _ M);
 cbn [any add value calculate cell eq_op eq lit];rewrite ?K,?L,?H,?Ac,?Su,?Pa,?F,?W,?P;
 destruct r as [[u|u o t|x t|l q|]|];repeat match goal with t:formula|-_=>destruct t|x:RecordRequests.base|-_=>destruct x|o:origin|-_=>destruct o end;
 try contradiction;try reflexivity.
 all: cbn [kind_of target_of target_word operand describe field address word view_word Nat.b2n Nat.eqb];
 unfold has_use;destruct (tags xs u=?opcode (eUse 0));reflexivity.
Qed.
