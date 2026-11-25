(** Allocate the residual observer and head-path graph once, and place
    the actual incoming superdevelopment into this observer using only
    the original head-path bound. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticEquality
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticWorkerBodyParallelProgram
 ArithmeticHeadPathProgram ArithmeticStandardBounds ArithmeticSuperdevelopment ArithmeticSourceModelWitnesses ArithmeticProjectedRawInput ArithmeticParallelPassObservation ArithmeticDomainSyntax
 ArithmeticFusedSymbolicHeadStore ArithmeticGuardedHeadStripSyntax ArithmeticGuardedHeadStripRows ArithmeticGuardedHeadStripPath ArithmeticFusedZeroFrameProvider.
Module ArithmeticGuardedHeadStorePath.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation hp:=ArithmeticHeadPathProgram.fact. Local Abbreviation hm:=ArithmeticHeadPathProgram.model. Local Abbreviation dev:=ArithmeticWorkerBodyParallelProgram.pass.
Local Abbreviation ready:=ArithmeticFusedSymbolicHeadStore.ready. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation box:=ArithmeticGuardedHeadStripSyntax.box.
Local Abbreviation limit:=ArithmeticStandardBounds.limit. Local Abbreviation weak:=ArithmeticGuardedHeadStripRows.weak.
Definition slots C H N T (p:nat->term) D Q (j:nat):=nth j [C;H;p 0;p 4;D;Q;N;T;p 2;p 5] Zero.
Definition single:=forall G B W R N T p n t c u x,derives G (model W R (Succ W))->derives G (ArithmeticNormalizedFacts.model N R (Succ W) T (Succ N))->
 derives G (ready B p)->derives G (Le (Add n t)B)->derives G (Le (Add n u)B)->derives G (Le c B)->
 derives G (weak N T n t c u)->derives G (ArithmeticFusedSymbolicHeadStore.step p n t x)->
 derives G (ArithmeticGuardedHeadStripPath.after (slots Zero Zero N T p Zero Zero)n x c u).
Definition uniform (one:single) G W R C H N T p D Q (mr:derives G (model W R (Succ W)))(mn:derives G (ArithmeticNormalizedFacts.model N R (Succ W) T (Succ N)))
 (store:derives G (ready (Add C C)p)):ArithmeticGuardedHeadStripPath.uniform G (slots C H N T p D Q).
Proof.
 intros J f m n t c u x bn bt bc bu w s. pose proof (m _ mr) as r;rewrite model_rename in r.
 pose proof (m _ mn) as k;rewrite ArithmeticNormalizedFacts.model_rename in k.
 pose proof (m _ store) as v;rewrite ArithmeticFusedSymbolicHeadStore.ready_ren in v.
 eapply (one J _ _ _ _ _ (ren f p)n t c u x r k v);[apply ArithmeticAdditionOrder.monotone;assumption|apply ArithmeticAdditionOrder.monotone;assumption|
 eapply transitive;[exact bc|apply ArithmeticAdditionCancellation.extend_right]|exact w|exact s].
Qed.
Record path G n x u k y j:=Path {
  syntax:term; syntax_table:term; super:term; developments:term; normalized:term; normal_table:term; heads:term; head_table:term;
  raw_model:derives G (model syntax syntax_table (Succ syntax)); super_model:derives G (ArithmeticSuperdevelopment.model super syntax_table (Succ syntax) developments);
  normal_model:derives G (ArithmeticNormalizedFacts.model normalized syntax_table (Succ syntax)normal_table(Succ normalized));
  head_model:derives G (hm heads normal_table (Succ normalized)head_table);
  count:derives G (Le j k); developed:derives G (dev super developments n u y); residual:derives G (hp heads head_table n x j y) }.
Definition at_store (one:single) G W R C H N T p n t k u x X
 (mr:derives G (model W R (Succ W)))(mn:derives G (ArithmeticNormalizedFacts.model N R (Succ W) T (Succ N)))(mh:derives G (hm C T (Succ N)H))
 (store:derives G (ready (Add C C)p))(input:derives G (hp C H n t k u))(seed:derives G (ArithmeticFusedSymbolicHeadStore.step p n t x))
 (go:forall J f,mv G J f->forall y j,path J (rn f n)(rn f x)(rn f u)(rn f k)y j->derives J (rename_formula f X)):derives G X.
Proof.
 pose (D:=limit (Add C (p 0))). eapply ex_elim;[exact (ArithmeticHeadPathProgram.exists_model G D (p 5)(Succ(p 2)))|].
 match goal with |-derives (?F::?J) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G F);pose (q:=and_right _ _ _ (here J F)) end.
 pose (p1:=ren S p). pose (v:=slots (rn S C)(rn S H)(rn S N)(rn S T)p1 (rn S D)(Var 0)).
 pose proof (m _ mr) as r;rewrite model_rename in r. pose proof (m _ mn) as norm;rewrite ArithmeticNormalizedFacts.model_rename in norm.
 pose proof (m _ mh) as head;rewrite ArithmeticHeadPathProgram.model_rename in head. pose proof (m _ store) as st;rewrite ArithmeticFusedSymbolicHeadStore.ready_ren in st.
 pose proof (m _ input) as h;rewrite ArithmeticHeadPathProgram.fact_rename in h.
 pose proof (m _ seed) as d;unfold ArithmeticFusedSymbolicHeadStore.step in d;rewrite ArithmeticWorkerBodyParallelProgram.pass_rename in d.
 match goal with |-derives ?J _=>assert (mm:derives J (ArithmeticGuardedHeadStripRows.tables v)) end.
 { unfold ArithmeticGuardedHeadStripRows.tables,v,slots,box;cbn [nth];apply and_intro;[exact head|apply and_intro;[exact q|unfold D;rewrite ArithmeticStandardBounds.limit_rename;apply reflexive]]. }
 pose (ok:=uniform one _ (rn S W)(rn S R)(rn S C)(rn S H)(rn S N)(rn S T) p1 (rn S D)(Var 0) r norm st).
 pose (end0:=ArithmeticGuardedHeadStripPath.through_path _ v _ _ _ _ _ mm ok h d).
 eapply (ArithmeticGuardedHeadStripSyntax.open_result _ _ _ _ _ _ _ end0);intros K g w j y row;unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof (w _ st) as s2;rewrite ArithmeticFusedSymbolicHeadStore.ready_ren in s2.
 pose proof (w _ q) as q2;rewrite ArithmeticHeadPathProgram.model_rename in q2.
 pose (f:=fun i=>g(S i));eapply (go K f (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ m w) y j).
 refine (Path _ _ _ _ _ _ _ (rn g(p1 1))(rn g(p1 3))(rn g(p1 0))(rn g(p1 4))(rn g(p1 2))(rn g(p1 5))(rn g(rn S D))(rn g(Var 0)) _ _ _ q2 _ _ _).
 - eapply and_left;exact s2.
 - eapply and_left;eapply and_right;exact s2.
 - eapply and_left;do 2 eapply and_right;exact s2.
 - unfold f;rewrite <-(rename_term_comp k g S);eapply and_left;exact row.
 - unfold f;rewrite <-(rename_term_comp n g S),<-(rename_term_comp u g S);eapply and_left;eapply and_right;exact row.
 - unfold f;rewrite <-(rename_term_comp n g S),<-(rename_term_comp x g S);do 2 eapply and_right;exact row.
Qed.
Theorem transport (one:single) G W R C H N T V B F L n t k u x X
 (mr:derives G (model W R (Succ W)))(mn:derives G (ArithmeticNormalizedFacts.model N R (Succ W) T (Succ N)))(mh:derives G (hm C T (Succ N)H))
 (mf:derives G (model B F (Succ B)))(ms:derives G (ArithmeticSuperdevelopment.model V F (Succ B)L))(scope:sc G n t)
 (h:derives G (hp C H n t k u))(edge:derives G (dev V L n t x))
 (go:forall J f,mv G J f->forall y j,path J (rn f n)(rn f x)(rn f u)(rn f k)y j->derives J (rename_formula f X)):derives G X.
Proof.
 eapply (ArithmeticFusedSymbolicHeadStore.fresh G (Add C C));intros J f p m st.
 pose proof (m _ mr) as r;rewrite model_rename in r. pose proof (m _ mn) as norm;rewrite ArithmeticNormalizedFacts.model_rename in norm.
 pose proof (m _ mh) as hm0;rewrite ArithmeticHeadPathProgram.model_rename in hm0. pose proof (m _ h) as h0;rewrite ArithmeticHeadPathProgram.fact_rename in h0.
 pose proof (m _ mf) as r1;rewrite model_rename in r1. pose proof (m _ ms) as s1;rewrite ArithmeticSuperdevelopment.model_rename in s1.
 pose proof (m _ edge) as d;rewrite ArithmeticWorkerBodyParallelProgram.pass_rename in d.
 eapply (at_store one J _ _ _ _ _ _ p _ _ _ _ _ _ r norm hm0 st h0).
 - eapply ArithmeticFusedSymbolicHeadStore.restrict;[exact st|exact r1|exact s1|apply ArithmeticAdditionOrder.monotone;apply ArithmeticDiscreteOrder.reflects;first [exact (field_bound _ _ _ _ _ 0 h0)|exact (field_bound _ _ _ _ _ 1 h0)]|
 exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m scope)|exact d].
 - intros K g more y j result0;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in result0.
   exact (go K (fun i=>g(f i)) (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ m more) y j result0).
Qed.
End ArithmeticGuardedHeadStorePath.
Print Assumptions ArithmeticGuardedHeadStorePath.transport.
