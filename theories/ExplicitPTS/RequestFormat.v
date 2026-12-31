From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMFrameLanes CompactViews ParallelJudgments RecordRequests
 PRAMWords RequestSources.

(** The eight public words of each row. A nested use selects the cached
    rectangle at its owning use site. A path supplies the two trail roots. *)
Inductive axis:=operation|shape|source1|source2|paired|target1|target2|owner.
Definition has_use xs p:=tags xs p=?opcode (eUse 0).
Definition kind_of xs (r:option demand):=match r with
 |None=>0|Some impossible=>1|Some (sort_test _)=>2|Some (path_test _ _)=>6
 |Some (type_test p (statement_field _) _)=>if has_use xs p then 5 else 4|_=>3 end.
Definition operand xs D (r:option demand):=match r with
 |Some (sort_test p)|Some (type_test p _ _)=>source xs D p
 |Some (equality x _)=>RecordRequests.literal (single x)|_=>missing end.
Definition target_of (r:option demand):=match r with
 |Some (type_test _ _ f)=>Some f|Some (equality _ x)=>Some (single x)|_=>None end.
Definition target_word xs a f:=let code:=encode (ptr xs) in match f with
 |None=>0|Some (single x)=>match a with target1=>code x|_=>0 end
 |Some (virtual_product x y)=>match a with paired=>1|target1=>code x|target2=>code y|_=>0 end end.
Definition word xs D p r a:=match a with
 |operation=>kind_of xs r|owner=>p|paired|target1|target2=>target_word xs a (target_of r)
 |shape=>view_word xs RequestSources.kind (operand xs D r)
 |source1=>match r with Some (path_test l _)=>l|_=>view_word xs RequestSources.left (operand xs D r) end
 |source2=>match r with Some (path_test _ t)=>t|_=>view_word xs RequestSources.right (operand xs D r) end end.
Definition port a:=match a with operation=>320|shape=>321|source1=>322|source2=>323
 |paired=>324|target1=>325|target2=>326|owner=>327 end.
