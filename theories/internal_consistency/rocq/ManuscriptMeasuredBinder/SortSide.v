From Stdlib Require Import List Lia.
From ManuscriptMeasuredBinder Require Bank Select Node SortProduct.
From ManuscriptFormationHeight Require Depth.
From ManuscriptFormationGraph Require RuleGraph MeasuredRow CutClause CutWalk.
From ManuscriptFormationOperator Require Side Carriers.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticCallBounds ArithmeticArgumentPruning
 ArithmeticTermTowerBounds ArithmeticSuccessorDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation U:=(unary TSort).
Local Abbreviation k:=RuleGraph.product.
Local Abbreviation px:=Workspace.price.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).

Record data G W R z (a:env) p i iv m c:Type:=Data{
 raw:derives G(model W R(Succ W)); grew:le G W z; fields:Workspace.small G a z;
 guard:derives G(RuleGraph.guard W R k a); index:derives G(row W R Natural[i;iv]);
 family:derives G(Eq(U i)(a 5));grade:derives G(Eq(nc 0)(a 7));
 domain:derives G(Side.saved z(SortProduct.dom a)p);
 reserve:le G(Succ(Succ p))m; within:le G(Succ m)c;bound:le G c z
}.
Local Set Implicit Arguments.
Arguments raw {_ _ _ _ _ _ _ _ _ _}. Arguments grew {_ _ _ _ _ _ _ _ _ _}.
Arguments fields {_ _ _ _ _ _ _ _ _ _}. Arguments guard {_ _ _ _ _ _ _ _ _ _}.
Arguments index {_ _ _ _ _ _ _ _ _ _}. Arguments family {_ _ _ _ _ _ _ _ _ _}.
Arguments grade {_ _ _ _ _ _ _ _ _ _}. Arguments domain {_ _ _ _ _ _ _ _ _ _}.
Arguments reserve {_ _ _ _ _ _ _ _ _ _}. Arguments within {_ _ _ _ _ _ _ _ _ _}. Arguments bound {_ _ _ _ _ _ _ _ _ _}.
Unset Implicit Arguments.
Theorem move G J f W R z a p i iv m c (mv0:mv G J f)(D:data G W R z a p i iv m c):
 data J(rn f W)(rn f R)(rn f z)(act f a)(rn f p)(rn f i)(rn f iv)(rn f m)(rn f c).
Proof.
 constructor.
 - pose proof(mv0 _ (raw D))as h;rewrite model_rename in h;exact h.
 - exact(mv0 _ (grew D)).
 - exact(fun j=>mv0 _ (fields D j)).
 - pose proof(mv0 _ (guard D))as h;unfold RuleGraph.guard in h|-*;rewrite CutWalk.values_ren in h;exact h.
 - pose proof(mv0 _ (index D))as h;rewrite fact_rename in h;exact h.
 - pose proof(mv0 _ (family D))as h;cbn [rename_formula]in h;rewrite ArithmeticArgumentPruning.unary_rename in h;exact h.
 - exact(mv0 _ (grade D)).
 - pose proof(mv0 _ (domain D))as h;rewrite Side.moved,SortProduct.dom_ren in h;exact h.
 - exact(mv0 _ (reserve D)).
 - exact(mv0 _ (within D)).
 - exact(mv0 _ (bound D)).
Qed.
Theorem save G W R z out a p i iv m c (D:data G W R z a p i iv m c)
 (pay:le G(ArithmeticTermTowerBounds.iterate 2442 z)out):
 derives G(Side.saved out(RuleGraph.label k a)c).
Proof.
 eapply(Bank.publish _ _ _ _ _ pay);intros J f mf S H target dim.
 pose(d:=move _ _ _ _ _ _ _ _ _ _ _ _ mf D).
 pose(Z:=rn f z). pose(Q:=Bank.width Z). pose(V:=px Q).
 eapply(Select.one J Z Q S V H _ _ _ target dim(Node.low _ Z)(Node.high _ Z)(domain d)).
 intros I g mg key h small paid tree dep.
 pose(d':=move _ _ _ _ _ _ _ _ _ _ _ _ mg d).
 rewrite MeasuredRow.ren,!CutClause.label_ren,!Bank.width_ren.
 unfold Workspace.price;rewrite !ArithmeticTermTowerBounds.iterate_rename,!Bank.width_ren.
 pose proof(mg _ target)as M;rewrite model_rename,Bank.width_ren in M.
 pose proof(mg _ dim)as T;rewrite Depth.model_ren in T;unfold Workspace.price in T;rewrite ArithmeticTermTowerBounds.iterate_rename,Bank.width_ren in T.
 rewrite SortProduct.dom_ren in tree;unfold Q,Z in tree;rewrite Bank.width_ren in tree.
 unfold V,Q,Z,Workspace.price in dep;rewrite ArithmeticTermTowerBounds.iterate_rename,Bank.width_ren in dep.
 pose(grow:=transitive _ _ _ _ (grew d')(Node.low _ _)).
 pose(num:=index d').
 eapply(SortProduct.from_domain _ _ _ _ _ key h _ _ _ _ M T(fields d')
  (Carriers.guards _ _ _ _ _ _ _ (raw d')M grow(guard d'))
  (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ grow(raw d')M num)(family d')(grade d')tree dep small).
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 num)(grew d')).
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 num)(grew d')).
 - exact(transitive _ _ _ _ (ArithmeticSuccessorDeductions.successor_monotone _ _ _
   (ArithmeticSuccessorDeductions.successor_monotone _ _ _ paid))(reserve d')).
 - exact(within d').
 - exact(bound d').
Qed.
Print Assumptions save.
