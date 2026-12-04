(** Bounded minimization starts at the input code, which is always a cover.
    Its output and both observers share the same arithmetic interpretation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From UniformTarget Require Cut.
From ModelSelection Require Search.
From RankSep Require Import Rules Mask Edges Domain Filter Singleton.
From RankMeet Require Import Rows Least Finite Endpoint.
From RankPrefix Require Bank SearchBank Trim Policy Patterns.
Import FirstOrder FunctionalSyntax ListNotations.
Local Abbreviation C := (Bank.condition Bank.palette).
Local Abbreviation lhs u := (conjunction_left _ _ _ _ u).
Local Abbreviation rhs u := (conjunction_right _ _ _ _ u).
Local Ltac fetch e H P := constr:(mem C H P ltac:(cbn;tauto) _ e).
Theorem raw:seq C[named true 2 3]collected.
Proof. exact(Policy.collect Patterns.membership Bank.palette (or_introl eq_refl)). Qed.
Section RankWindow.
Variable menu:list form.
Local Abbreviation D := (Bank.condition menu).
Local Ltac freshEvidence e H P:=constr:(mem D H P ltac:(cbn;tauto) _ e).
Lemma rank_at:seq D[leq 4 2;named true 2 3](ex 5(named true 4 5)).
Proof.
 openw 32 (meet Trim.paid(Trim.small 3));[apply(right _ _ (bin Name(V 2)(V 3)));hyp|].
 openw 5 Filter.pair_rank.
 - intros n e;match goal with |-derives(map _ ?H)_=>
    let v:=freshEvidence e H (named true 2 3) in pose(nm:=v);
    let v:=freshEvidence e H (leq 4 2) in pose(le:=v);
    let v:=freshEvidence e H (meet Trim.paid(Trim.small 3)) in pose(t:=v) end.
   rewrite Bank.read_name in nm by discriminate.
   pose(na:=Domain.original _ true _ _ (Bank.original _ _ _ _ nm)).
   pose(xh:=Cut.below_twice _ _ _ _ (RankCut.Geometry.order_rank _ _ _ na)(RankExt.Endpoint.band_bound _ _ _ na)le).
   exact(partition _ _ _ _ (lhs(lhs t))(Cut.below_twice _ _ _ _(Edges.good _ _ (lhs(lhs t)))(rhs t)xh)(rhs t)(rhs(lhs(lhs na)))xh).
 - apply give;intros n e;match goal with |-derives(map _ ?H)_=>
    let v:=freshEvidence e H (named true 2 3) in pose(nm:=v);
    let v:=freshEvidence e H (leq 4 2) in pose(le:=v);let v:=freshEvidence e H Filter.pair_rank in pose(rk:=v) end.
   rewrite Bank.read_name in nm by discriminate;rewrite Bank.read_name by discriminate.
   pose(prev:=Bank.original _ _ _ _ nm);pose(na:=Domain.original _ true _ _ prev).
   pose(xh:=Cut.below_twice _ _ _ _ (RankCut.Geometry.order_rank _ _ _ na)(RankExt.Endpoint.band_bound _ _ _ na)le).
   apply conjunction_intro;[exact(lhs(Domain.transfer _ true _ _ _ _ prev(rhs rk)xh(lhs rk)))|
    exact(Bank.inherit _ _ _ _ (rhs nm)(lhs rk))].
Qed.
End RankWindow.
Definition rank:=rank_at Bank.palette.
(** Narrow just the observer in an already obtained old universal row. *)
Lemma narrow {n} G (e:nat->term n) p (pure:forall m u,@read window m u p=read C u p):
 derives G(read window e(forall_name true 6 7 p))->derives G(read C e(forall_name true 6 7 p)).
Proof.
 intro law;apply universal_intro,universal_intro,implication_intro.
 pose(f:=up(up e 6)7).
 match goal with |-derives (?M::map _ (map _ ?J))_=>pose(nm:=here_rule (map(frename fsucc)(map(frename fsucc)J)) M)end.
 clearbody nm. match type of nm with derives ?J _=>change(derives J(read C f(named true 6 7))) in nm end.
 rewrite Bank.read_name in nm by discriminate.
 assert(d:derives (map(frename fsucc)(map(frename fsucc)G))
  (read window f(imp(named true 6 7)p))).
 { pose(pr:=ModelChoice.Moves.proof _ _ law _ fsucc _ (fun F H=>in_map _ _ _ H)).
   pose(pp:=ModelChoice.Moves.proof _ _ pr _ fsucc _ (fun F H=>in_map _ _ _ H)).
   set(env:=fun j=>trename fsucc(trename fsucc(e j))).
   assert(eq:frename fsucc(frename fsucc(read window e(forall_name true 6 7 p)))=read window env(forall_name true 6 7 p)).
   { rewrite (raised window fsucc _ e (fun j=>trename fsucc(e j)) (fun _=>eq_refl)).
     apply raised;reflexivity. }
   rewrite eq in pp.
   pose(l:=all_at window _ env 6 _ (variable(fsucc fzero))pp).
   pose(out:=all_at window _ _ 7 _ (variable fzero)l).
   erewrite agree;[exact out|intros j _;unfold f,env,up,set;destruct(j=?7),(j=?6);reflexivity]. }
 change(derives (read C f(named true 6 7)::map(frename fsucc)(map(frename fsucc)G))(read C f p));rewrite <-pure;eapply (implication_elim _ _ (read window f(named true 6 7)) _);[apply under;exact d|].
 rewrite Singleton.read_name by discriminate;exact(Bank.original _ _ _ _ nm).
Qed.
