(** Accept each physical child either at its original key or in its saved
    measured packet. Only the chosen height is charged to the old parent. *)
From Stdlib Require Import List Lia.
From ManuscriptMeasuredBinder Require Bank Select Node Forest.
From ManuscriptFormationOperator Require Side Carriers.
From ManuscriptFormationGraph Require RuleGraph CutClause CutWalk MeasuredRow.
From ManuscriptFormationHeight Require Depth.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation tree W R p j:=(fact R(Succ W)Tree[p;j]).
Local Abbreviation px:=Workspace.price.
Definition job G W R z m j:Type:=(derives G(Side.saved z j m)+{p:term & (derives G(tree W R p j)*le G p m)%type})%type.
Fixpoint jobs G W R z m js:Type:=match js with
 |[]=>unit|j::ls=>(job G W R z m j*jobs G W R z m ls)%type end.
Lemma moved G J f W R z m (mv0:mv G J f):forall js,jobs G W R z m js->
 jobs J(rn f W)(rn f R)(rn f z)(rn f m)(map(rn f)js).
Proof.
 induction js as [|j js ih];intros plan;[exact tt|split;[|exact(ih(snd plan))]].
 destruct(fst plan)as [s|[p [r bound]]].
 - left;rewrite <-Side.moved;exact(mv0 _ s).
 - right;exists(rn f p);pose proof(mv0 _ r)as tr;rewrite fact_rename in tr;exact(tr,mv0 _ bound).
Qed.
Lemma prepare G W R z S H m (Q:=Bank.width z)(V:=px Q)
 (src:derives G(raw W R))(dst:derives G(raw Q S))(dim:derives G(Depth.model V H))(inc:le G W z):
 forall js,jobs G W R z m js->Forest.inputs G z Q S V H m js.
Proof.
 induction js as [|j js ih];intros plan;[exact tt|split;[|exact(ih(snd plan))]].
 destruct(fst plan)as [one|[p [row cost]]].
 - exact(Forest.selected _ _ _ _ _ _ _ _ _ dst dim(Node.low _ z)(Node.high _ z)(reflexive _ _)one).
 - pose(grow:=transitive _ _ _ _ inc(Node.low G z)).
   exact(Forest.original _ _ _ _ _ _ _ _ _ _ _ src dst dim inc grow
   (ArithmeticTermTowerBounds.monotone 256 _ _ _ grow)cost row).
Qed.
Theorem save G W R z out k a m c
 (src:derives G(raw W R))(inc:le G W z)(pay:le G(ArithmeticTermTowerBounds.iterate 2442 z)out)
 (fit:Workspace.small G a z)(guard:derives G(RuleGraph.guard W R k a))(tests:derives G(RuleGraph.tests k a))
 (plan:jobs G W R z m(RuleGraph.kids k a))(within:le G(Succ m)c)(bound:le G c z):
 derives G(Side.saved out(RuleGraph.label k a)c).
Proof.
 eapply(Bank.publish _ _ _ _ _ pay);intros J f mf S H dst dim.
 pose proof(mf _ src)as M;rewrite model_rename in M.
 pose(P:=moved _ _ _ _ _ _ _ mf _ plan).
 pose(items:=prepare _ _ _ _ _ _ _ M dst dim(mf _ inc)_ P).
 eapply(Forest.collect _ _ _ _ _ _ _ _ _ items);intros I g mg ps len limits rows.
 pose(move:=Select.join _ _ _ _ _ mf mg);set(l:=fun i=>g(f i)).
 assert(joined:forall js,map(rn g)(map(rn f)js)=map(rn l)js).
 { intro js;rewrite map_map;apply map_ext;intros x;exact(ArithmeticEquality.rename_term_comp x g f). }
 rewrite joined,CutClause.kids_ren in rows.
 rewrite MeasuredRow.ren,ArithmeticEquality.rename_term_comp,CutClause.label_ren.
 unfold Workspace.price;rewrite !ArithmeticTermTowerBounds.iterate_rename,!Bank.width_ren.
 pose proof(mg _ dst)as D;rewrite model_rename in D;cbn [rename_term] in D;rewrite !Bank.width_ren in D.
 pose proof(mg _ dim)as T;rewrite Depth.model_ren in T;unfold Workspace.price in T;rewrite ArithmeticTermTowerBounds.iterate_rename,Bank.width_ren in T.
 pose proof(move _ src)as M0;rewrite model_rename in M0.
 pose proof(move _ guard)as gd;unfold RuleGraph.guard in gd;rewrite CutWalk.values_ren in gd.
 pose proof(move _ tests)as ts;unfold RuleGraph.tests in ts;rewrite ArithmeticFormulaActions.rename_subst_formula in ts.
 set(z':=rn l z).
 pose(grow:=transitive _ _ _ _ (move _ inc)(Node.low _ z')).
 assert(low:le I z'(Node.field z'))by(exact(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 I z')(ArithmeticTermTowerBounds.increasing 256 I(px z')))).
 unfold Workspace.price in rows;rewrite ArithmeticTermTowerBounds.iterate_rename,!Bank.width_ren in rows.
 rewrite !ArithmeticEquality.rename_term_comp in D,T,rows|-*.
 rewrite ?(ArithmeticEquality.rename_term_comp m g f) in rows. rewrite ?(ArithmeticEquality.rename_term_comp c g f).

 refine(Node.write _ z' _ _ k(act l a)ps(rn l m)(rn l c) D T(fun j=>transitive _ _ _ _ (move _ (fit j))low)
  (Carriers.guards _ _ _ _ _ _ _ M0 D grow gd)ts _ _ (Forest.written _ _ _ _ _ _ _ _ rows)
  (Forest.heights _ _ _ _ _ _ _ _ rows)(move _ within)(move _ bound)).
 - rewrite <-CutClause.kids_ren,length_map;rewrite length_map in len;exact len.
 - intros i x at0;pose proof(limits i x at0)as lim;cbn [rename_term]in lim;change(le I x(rn g(rn f z)))in lim;
   rewrite ArithmeticEquality.rename_term_comp in lim;exact(transitive _ _ _ _ lim low).
Qed.
Print Assumptions save.
