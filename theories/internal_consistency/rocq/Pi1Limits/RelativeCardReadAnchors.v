(** The actual empty and singleton tags satisfy every NAT margin. This
    supplies both tag slots of a common-margin graph certificate. *)
From Hw Require Import Theories Syntax HSetoidSemantics.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery
 RelativeCardCore RelativeCardOrdinals RelativeCardReadAtoms RelativeCardReadSingle.
Unset Implicit Arguments.
Section Objects.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation E := (RelativeHLogic.eqv B M).
Local Abbreviation R := (RelativeHLogic.member B M).
Local Abbreviation core := (RelativeCardCore.core B M).
Local Abbreviation N := (RelativeCardOrdinals.natural_core B M).
Local Abbreviation natural := (RelativeDomain.natural B M).
Local Abbreviation margin := (RelativeDomain.margin B M).
Lemma ranks a (ca:core a) n : RelativeDomain.rank B M n a.
Proof.
 destruct n as[|n];[apply RelativeHLogic.refl,hm|].
 intro deny;apply ca;intros[alpha [na member]]. apply deny;exists(hs_hierarchy M alpha).
 split;[exact member|apply RelativeCardOrdinals.rank_hierarchy;[exact hm|apply(proj2 na)]].
Qed.
Lemma on_margin a (na:N a) n : margin n a.
Proof. exact(proj2(RelativeDomain.at_margin B M n (fun _=>a))(conj(proj1 na)(proj2 na n))). Qed.
Theorem natural_tags l r (cl:core l)(cr:core r)(empty:RelativeCardOrdinals.empty_set B M l)
 (one:forall x,R x r <-> E x l):N l /\ N r.
Proof.
 assert(nl:natural l)by(apply RelativeCardOrdinals.empty_nat;assumption).
 split;split;try exact nl;try (intro n;apply ranks;assumption).
 apply(RelativeCardOrdinals.succ_nat B M hm l r nl).
 intro x;rewrite one;split.
 - intro eqx;apply RelativeR.unit;now left.
 - intros sum deny;apply sum;intros [eqx|mem];[apply eqx,deny|exact(empty x mem)].
Qed.
Theorem common l r (cl:core l)(cr:core r)(empty:RelativeCardOrdinals.empty_set B M l)
 (one:forall x,R x r <-> E x l) n : margin n l /\ margin n r.
Proof. destruct(natural_tags l r cl cr empty one)as[nl nr];split;apply on_margin;assumption. Qed.

Theorem install
 (supplier:forall l r, N l -> N r -> RelativeCardOrdinals.empty_set B M l ->
   (forall x,R x r <-> E x l) -> (E l r->B) -> RelativeCardReadAtoms.graphs B M l r):
 RelativeCardReadSingle.canonical_graphs B M.
Proof.
 intros l r cl cr empty one apart;destruct(natural_tags l r cl cr empty one) as[nl nr].
 apply supplier;assumption.
Qed.
End Objects.
Print Assumptions natural_tags.
Print Assumptions common.
Print Assumptions install.
