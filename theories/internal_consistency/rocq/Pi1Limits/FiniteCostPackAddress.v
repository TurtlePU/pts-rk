(** The physical address is (i+e)^2+i. Distinct antidiagonals occupy
    disjoint intervals, even when both coordinates are nonstandard. *)
From Stdlib Require Import Setoid Morphisms Ring.
From Pi1Limits Require Export FiniteCostPackProduct.
Open Scope pack_scope.
Unset Implicit Arguments.
Definition address {M}(i e:@expr M):=(i+e)*(i+e)+i.
Definition at_address i e:=add(mul(add i e)(add i e))i.
#[global] Instance address_proper M:Proper(same ==> same ==> same)(@address M).
Proof. intros a b eq c d eq';unfold address;now setoid_rewrite eq;setoid_rewrite eq'. Qed.
Section Address.
Context {M:ea_rel_structure}(classic:forall P:Prop,~~P->P)(hm:er_model M).
Add Ring address_semiring : (semiring classic hm).
Local Abbreviation E:=(@expr M).
Local Abbreviation next:=(@unary M 0%nat).
Local Abbreviation chain:=(trans classic hm).
Lemma add_mono (a b c d:E)(ab:a<=b)(cd:c<=d):a+c<=b+d.
Proof. eapply chain;[apply(proj2(le_add classic hm c d a)),cd|].
 setoid_replace (a+d) with (d+a) by ring;setoid_replace (b+d) with(d+b) by ring.
 apply(proj2(le_add classic hm a b d)),ab.
Qed.
Lemma mul_mono (a b c d:E)(ab:a<=b)(cd:c<=d):a*c<=b*d.
Proof.
 eapply chain;[exact(le_times classic hm _ _ _ ab)|].
 setoid_replace (b*c) with(c*b) by ring;setoid_replace(b*d)with(d*b) by ring.
 apply le_times;assumption.
Qed.
Lemma address_mon (a b c d:E)(ab:a<=b)(cd:c<=d):address a c<=address b d.
Proof. apply add_mono;[apply mul_mono;apply add_mono;assumption|assumption]. Qed.
Lemma separated (i e j w:E)(gap:next(i+e)<=j+w): next(address i e)<=address j w.
Proof.
 set(s:=i+e). eapply chain;[|apply lower;assumption].
 eapply chain;[|apply(mul_mono _ _ _ _ gap gap)].
 setoid_rewrite (succ_plus hm); unfold address;fold s.
 eapply chain;[apply(add_mono _ _ _ _ (add_mono _ _ _ _ (refl classic hm _)(lower classic hm i e))(refl classic hm 1))|].
 setoid_replace ((s+1)*(s+1)) with ((s*s+s+1)+s) by ring.
 apply lower;assumption.
Qed.
Theorem injective (i e j w:E)(eq:address i e==address j w):i==j /\ e==w.
Proof.
 assert(no:forall a u b v:E,address a u==address b v -> ~next(a+u)<=b+v).
 { intros a u b v same gap;pose proof(separated a u b v gap)as leq.
   setoid_rewrite <-same in leq;exact(succ_not classic hm _ leq). }
 assert(sum:i+e==j+w).
 { destruct(le_total classic hm (i+e)(j+w))as [ij|ji].
   - destruct(discrete classic hm _ _ ij);[assumption|exfalso;eapply(no i e j w eq);assumption].
   - destruct(discrete classic hm _ _ ji);[symmetry;assumption|exfalso;eapply(no j w i e);[symmetry;exact eq|assumption]]. }
 unfold address in eq;setoid_rewrite sum in eq.
 pose proof(cancel_add classic hm _ _ _ eq)as ij;split;[exact ij|].
 setoid_rewrite ij in sum;apply(cancel_add classic hm _ _ _ sum).
Qed.
End Address.
Print Assumptions injective.
