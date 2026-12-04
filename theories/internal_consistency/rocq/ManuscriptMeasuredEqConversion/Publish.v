(** Install either cast in prescribed common raw and depth tables. *)
From ManuscriptMeasuredEqConversion Require Write.
From ManuscriptMeasuredBinder Require Bank Select Node.
From ManuscriptFormationOperator Require Side.
From ManuscriptFormationGraph Require MeasuredRow RuleGraph CutWalk.
From ManuscriptFormationHeight Require Depth.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
From Stdlib Require Import List.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation px:=Workspace.price.
Module Rule15 := ManuscriptMeasuredEqConversion.Rows.

Record data G W R z (a:env) (side:bool) p r s c := Data {
 source:derives G(model W R(Succ W)); grew:le G W z;
 guard:derives G(RuleGraph.guard W R RuleGraph.conversion_eq a);
 equation:derives G(fact R(Succ W)Tree[r;Rule15.equation a]);
 selected:derives G(Side.saved z(Rule15.typing side a)p);
 first_height:le G p s; second_height:le G r s; paid:le G(Succ s)c; bound:le G c z
}.
Arguments source {_ _ _ _ _ _ _ _ _ _}.
Arguments grew {_ _ _ _ _ _ _ _ _ _}.
Arguments guard {_ _ _ _ _ _ _ _ _ _}.
Arguments equation {_ _ _ _ _ _ _ _ _ _}.
Arguments selected {_ _ _ _ _ _ _ _ _ _}.
Arguments first_height {_ _ _ _ _ _ _ _ _ _}.
Arguments second_height {_ _ _ _ _ _ _ _ _ _}.
Arguments paid {_ _ _ _ _ _ _ _ _ _}.
Arguments bound {_ _ _ _ _ _ _ _ _ _}.

Lemma move G J f W R z a side p r s c (m:mv G J f)(D:data G W R z a side p r s c):
 data J(rn f W)(rn f R)(rn f z)(act f a)side(rn f p)(rn f r)(rn f s)(rn f c).
Proof.
 constructor.
 - pose proof(m _ (source D))as t;rewrite model_rename in t;exact t.
 - exact(m _ (grew D)).
 - pose proof(m _ (guard D))as t;unfold RuleGraph.guard in t|-*;rewrite CutWalk.values_ren in t;exact t.
 - pose proof(m _ (equation D))as t;rewrite fact_rename in t;cbn [map]in t;rewrite Rule15.equation_ren in t;exact t.
 - pose proof(m _ (selected D))as t;rewrite Side.moved,Rule15.typing_ren in t;exact t.
 - exact(m _ (first_height D)).
 - exact(m _ (second_height D)).
 - exact(m _ (paid D)).
 - exact(m _ (bound D)).
Qed.

Theorem at_tables G W R z a side p r s c S H (Q:=Bank.width z)(V:=px Q)
 (D:data G W R z a side p r s c)(raw:derives G(model Q S(Succ Q)))(dim:derives G(Depth.model V H)):
 derives G(MeasuredRow.pack Q S V H(Rule15.target side a)c).
Proof.
 eapply(Select.one G z Q S V H _ _ _ raw dim(Node.low _ z)(Node.high _ z)(selected D)).
 intros J f m k h fit ht tree dep.
 pose(d:=move _ _ _ _ _ _ _ _ _ _ _ _ m D).
 rewrite MeasuredRow.ren,Rule15.target_ren. unfold V,Q,Workspace.price;
 rewrite ArithmeticTermTowerBounds.iterate_rename,Bank.width_ren.
 pose proof(m _ raw)as M;unfold Q in M;rewrite model_rename,Bank.width_ren in M.
 pose proof(m _ dim)as T;unfold V,Q,Workspace.price in T;rewrite Depth.model_ren,ArithmeticTermTowerBounds.iterate_rename,Bank.width_ren in T.
 unfold Q in tree;rewrite Rule15.typing_ren,Bank.width_ren in tree.
 unfold V,Q,Workspace.price in dep;rewrite ArithmeticTermTowerBounds.iterate_rename,Bank.width_ren in dep.
 pose(result:=Write.keyed J(rn f W)(rn f R)(rn f z)(rn f S)(rn f H)(act f a)side k(rn f r)h(rn f s)(rn f c)
   (source d)(grew d)M T(guard d)(equation d)tree dep fit
   (transitive _ _ _ _ ht(first_height d))(second_height d)(paid d)(bound d)).
 exact(MeasuredRow.put _ _ _ _ _ _ _ _ _ (and_left _ _ _ result)
   (and_left _ _ _(and_right _ _ _ result))(and_right _ _ _(and_right _ _ _ result))).
Qed.

Theorem saved G W R z out a side p r s c (D:data G W R z a side p r s c)
 (pay:le G(ArithmeticTermTowerBounds.iterate 2442 z)out):
 derives G(Side.saved out(Rule15.target side a)c).
Proof.
 eapply(Bank.publish _ _ _ _ _ pay);intros J f m S H raw dim.
 rewrite Rule15.target_ren.
 exact(at_tables _ _ _ _ _ _ _ _ _ _ _ _ (move _ _ _ _ _ _ _ _ _ _ _ _ m D)raw dim).
Qed.
Print Assumptions at_tables.
Print Assumptions saved.
