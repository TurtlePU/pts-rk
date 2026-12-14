(** A single choice of full/label wires carries the tagger row, both scope
    rows at the actual numeric depth, and the source-root head/peak cap. *)
From ManuscriptArithmeticElaboration Require Export SourceCapRows.
From ManuscriptDegreeDescent Require DegreeCaps.
From ManuscriptArithmeticDecoration Require Import Storage TagPackets.
From ManuscriptArithmeticPass Require Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticUniversalBlocks ArithmeticNaturalFunctionality ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation ev f e := (fun i:nat=>f(e i)).
Definition joined (e:nat->term) n c x h := And(PassScopePacket.fields(e 0)(e 2)(e 3)(e 4)n c x h)
 (DegreeCaps.cap(e 5)(e 6)x h(e 7)(e 7)).
Definition packet (e:nat->term) n c := ArithmeticBoundedQuantifierBlocks.exists_block 2 (ceiling(e 0))
 (joined(ev (up 2) e)(up 2 n)(up 2 c)(Var 1)(Var 0)).
Lemma joined_sub e n c x h s:subst_formula s(joined e n c x h)=joined(ev(st s)e)(st s n)(st s c)(st s x)(st s h).
Proof. unfold joined,DegreeCaps.cap;cbn[subst_formula];rewrite PassScopePacket.fields_sub,fact_subst;reflexivity. Qed.
Lemma packet_sub e n c s:subst_formula s(packet e n c)=packet(ev(st s)e)(st s n)(st s c).
Proof. unfold packet;rewrite ArithmeticGroundHornSyntax.block_subst,ceiling_sub,joined_sub.
 unfold joined;cbn beta;rewrite !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma packet_ren e n c f:rename_formula f(packet e n c)=packet(acted f e)(rn f n)(rn f c).
Proof. rewrite <-ArithmeticDomainSyntax.variables_substitution,packet_sub;unfold acted,packet,joined;cbn beta;
 rewrite !ArithmeticSubstitutionComposition.term_variables;reflexivity. Qed.
Lemma joined_ren e n c x h f:rename_formula f(joined e n c x h)=joined(acted f e)(rn f n)(rn f c)(rn f x)(rn f h).
Proof. rewrite <-ArithmeticDomainSyntax.variables_substitution,joined_sub;unfold acted,joined;cbn beta;
 rewrite !ArithmeticSubstitutionComposition.term_variables;reflexivity. Qed.
Lemma seal G e n c x h (P:derives G(joined e n c x h)):derives G(packet e n c).
Proof.
 pose(a:=fun i=>nth i[h;x]Zero). pose(row:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ P))).
 eapply(ArithmeticWitnessAssignments.witnesses _ 2 _ _ a).
 - intros [|[|i]] ok;try lia;apply ArithmeticDiscreteOrder.reflects;
   first[exact(field_bound _ _ _ _ _ 2 row)|exact(field_bound _ _ _ _ _ 1 row)].
 - rewrite joined_sub;unfold joined;cbn beta;rewrite !ArithmeticLocalAssignments.assign_up;exact P.
Qed.
Lemma retarget G e n c c' (same:derives G(Eq c c'))(p:derives G(packet e n c)):derives G(packet e n c').
Proof.
 pose proof(eq_subst G c c' (packet(acted S e)(shift_term n)(Var 0)))as E.
 unfold inst in E;rewrite !packet_sub in E;unfold packet,joined,acted in E;cbn beta in E;
 rewrite !instantiate_shift_term in E;exact(E same p).
Qed.
Lemma open_packet G e n c Z (p:derives G(packet e n c))
 (use:forall J f,extends G J f->forall x h,derives J(joined(acted f e)(rn f n)(rn f c)x h)->derives J(rename_formula f Z)):
 derives G Z.
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact p].
 apply(use _ (fun i=>2+i) ltac:(intros A F;apply under,ArithmeticBoundedQuantifierBlocks.push,F)(Var 1)(Var 0));apply here. Qed.
Definition resources (e:nat->term):=And(PassScopeStep.resources(e 0)(e 2)(e 3)(e 4))
 (And(DegreeCaps.table(e 5)(e 3)(e 4)(e 6))
 (And(Le(Workspace.price(ceiling(e 0)))(e 5))(And(Le(Workspace.price(e 0))(e 3))(Le(e 7)(e 0))))).
Lemma resources_sub e s:subst_formula s(resources e)=resources(ev(st s)e).
Proof. unfold resources;cbn[subst_formula];rewrite PassScopeStep.resources_sub,DegreeCaps.table_sub;
 unfold Workspace.price;cbn[st];rewrite !ArithmeticTermTowerBounds.iterate_subst,ceiling_sub;reflexivity. Qed.
Lemma resources_ren e f:rename_formula f(resources e)=resources(acted f e).
Proof. rewrite <-ArithmeticDomainSyntax.variables_substitution,resources_sub;unfold resources,acted;cbn beta;
 rewrite !ArithmeticSubstitutionComposition.term_variables;reflexivity. Qed.

Definition point e c j d D t A n:=Imp(Eq j(tj d D t A))(Imp(fact(e 1)(Succ(e 0))Natural[d;n])(packet e n c)).
Definition query (e:nat->term) c j:=ArithmeticBoundedQuantifierBlocks.alls 5 (e 0)
 (point(ev(up 5)e)(up 5 c)(up 5 j)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0)).
Definition claim (e:nat->term) c j:=Imp(Le c(e 7))(query e c j).
Definition template:=claim(fun i=>Var(2+i))(Var 1)(Var 0).
Lemma point_sub e c j d D t A n s:subst_formula s(point e c j d D t A n)=
 point(ev(st s)e)(st s c)(st s j)(st s d)(st s D)(st s t)(st s A)(st s n).
Proof. unfold point;cbn[subst_formula];rewrite fact_subst,packet_sub;reflexivity. Qed.
Lemma value e c j:result template e c j=claim e c j.
Proof. unfold result,template,claim,query;cbn[subst_formula];rewrite ArithmeticUniversalBlocks.block_subst,point_sub;
 unfold point,packet,joined;cbn beta;rewrite !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma small:bounded template.
Proof. unfold template,claim,query,point;apply bounded_imp;[constructor|].
 apply ArithmeticBoundedQuantifierBlocks.alls_bounded,bounded_imp;[constructor|].
 apply bounded_imp;[apply fact_bounded|apply ArithmeticBoundedQuantifierBlocks.exists_bounded].
 unfold joined,PassScopePacket.fields,TagPackets.ready_formula,PassScopes.pair,PassScopes.scoped,DegreeCaps.cap;
 repeat first[apply fact_bounded|apply bounded_and|constructor].
Qed.
Lemma read G e c d D t A n (cl:derives G(claim e c(tj d D t A)))(fit:derives G(Le c(e 7)))
 (tree:derives G(fact(e 1)(Succ(e 0))Tree[c;tj d D t A]))(num:derives G(fact(e 1)(Succ(e 0))Natural[d;n])):
 derives G(packet e n c).
Proof.
 pose(a:=fun i=>nth i[n;A;t;D;d]Zero).
 assert(ok:forall i,i<5->derives G(Le(a i)(e 0))).
 { intros [|[|[|[|[|i]]]]] h;try lia;cbn[a nth];first[apply ArithmeticDiscreteOrder.reflects;exact(field_bound _ _ _ _ _ 1 num)|PacketRows.in_label tree]. }
 pose proof(ArithmeticUniversalBlocks.assigned 5 _ _ _ a ok (imp_elim _ _ _ cl fit))as row.
 rewrite point_sub in row;unfold point,packet,joined in row;cbn beta in row;rewrite !ArithmeticLocalAssignments.assign_up in row.
 exact(imp_elim _ _ _ (imp_elim _ _ _ row(eq_reflexivity _ _))num).
Qed.
Lemma publish G e c d D t A n (md:derives G(model(e 0)(e 1)(Succ(e 0))))
 (num:derives G(fact(e 1)(Succ(e 0))Natural[d;n])) (P:derives G(packet e n c)):derives G(query e c(tj d D t A)).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 match goal with |-derives (?N::?F::?J) _=>pose(m:=fun A (p:derives G A)=>under _ N _ (under _ F _ (ArithmeticBoundedQuantifierBlocks.push 5 (e 0) G A p)));
 pose (eqn:=under _ N _ (here J F));pose (nrow:=here (F::J) N) end.
 destruct (ArithmeticTypedSourceApplicationRules.tj_fields _ _ _ _ _ _ _ _ _ eqn)as [hd _].
 pose proof(m _ num)as first;unfold ArithmeticQuantifierBlocks.raise in first;rewrite fact_rename in first.
 pose proof(m _ md)as original;unfold ArithmeticQuantifierBlocks.raise in original;rewrite model_rename in original.
 pose (arg:=ArithmeticCheckerFacts.two_equal _ _ _ _ _ _ _ _ hd (eq_reflexivity _ _) first).
 pose (eqdepth:=ArithmeticNaturalFunctionality.natural_unique _ _ _ _ _ _ original arg nrow).
 pose proof(m _ P)as formed;unfold ArithmeticQuantifierBlocks.raise in formed;rewrite packet_ren in formed.
 lazymatch type of formed with derives ?J(packet ?e1 ?k ?r)=>
 pose proof(eq_subst J k (Var 0)(packet(acted S e1)(Var 0)(shift_term r)))as E end.
 unfold inst in E;rewrite !packet_sub in E;unfold packet,joined,acted in E;cbn beta in E;
 rewrite !instantiate_shift_term in E;exact(E eqdepth formed).
Qed.
Print Assumptions seal.
Print Assumptions publish.
Print Assumptions read.
