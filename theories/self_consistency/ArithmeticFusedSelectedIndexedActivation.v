(** A physical subtree is active when it is the marked image of a
    reached, originally typed and ranked node. An auxiliary finite table
    carries these witnesses through induction on the physical rank row. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStructuralCallBounds ArithmeticCallSyntax ArithmeticFormulaActions ArithmeticCallArguments ArithmeticSelectedStampWitness ArithmeticRankStampWitness ArithmeticRankStampNodes ArithmeticTypedEnvironmentSyntax
 ArithmeticHereditaryNormalSyntax ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction ArithmeticFusedOccurrenceCopyInduction
 ArithmeticFusedSelectedIndexedPosition ArithmeticFusedSelectedIndexedQuery ArithmeticFusedSelectedIndexedFinite ArithmeticFusedSelectedIndexedLookup ArithmeticFusedSelectedQuerySource
 ArithmeticFusedSelectedQueryCopy ArithmeticFusedSelectedQuery ArithmeticFusedSelectedQueryTable ArithmeticFusedSelectedContext ArithmeticFusedSelectedPath
 ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkRules ArithmeticOccurrenceCopyDescent ArithmeticOffsetSubstitutionSetup ArithmeticFiniteSets
 ArithmeticFusedSelectedOperandLookup ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedIndexedActivation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation ss:=ArithmeticSuperdevelopmentSubstitutionInduction.sub. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters. Local Abbreviation sp:=ArithmeticOffsetSubstitutionSetup.subst_parameters.
Local Abbreviation occ:=ArithmeticFusedSelectedIndexedQuery.occurrence. Local Abbreviation row:=ArithmeticFusedSelectedTypedMark.row. Local Abbreviation typ:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation rank X:=(ArithmeticRankStampWitness.entry(obs X)(ranks X)).
Local Abbreviation code:=ArithmeticFusedSelectedQuery.code. Local Abbreviation width:=ArithmeticFusedSelectedQuerySource.width. Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap.
Local Abbreviation fd:=ArithmeticFusedSelectedTypedMarkRules.typed. Local Abbreviation movable:=ArithmeticSourceModelWitnesses.extends.
Definition contents:=ArithmeticFusedSelectedIndexedQuery.contents.
Definition label n t l:=code Zero n t l Zero Zero.
Definition matrix X Z P w k(s:fs):=And(Eq k(label(s 4)(s 8)(s 9)))(contents X Z P w(s 0)(s 1)(s 2)(s 3)(s 4)(s 5)(s 6)(s 7)(s 8)(s 9)(s 10)(s 11)(s 12)).
Definition contents_ren:=ArithmeticFusedSelectedIndexedQuery.contents_ren.
Definition contents_sub:=ArithmeticFusedSelectedIndexedQuery.contents_sub.
Lemma env X Z P w w' N E b c n x t l u m T g h (F:forall j,w j=w' j):contents X Z P w N E b c n x t l u m T g h=contents X Z P w' N E b c n x t l u m T g h.
Proof. unfold contents,ArithmeticFusedSelectedIndexedQuery.contents,occ,ArithmeticFusedSelectedIndexedQuery.path,ArithmeticFusedSelectedIndexedPosition.position,ArithmeticFusedSelectedIndexedPosition.anchor,ArithmeticFusedSelectedContext.state,width,ArithmeticFusedSelectedQuerySource.box,ArithmeticOccurrenceCopyDescent.move,ArithmeticOccurrenceCopyDescent.subterm,ArithmeticOccurrenceCopyDescent.sublabel;repeat rewrite F;reflexivity. Qed.
Lemma inst_at X Z P w N E b c n x t l u m T g h z:
 inst z(contents(ren S X)(shift_term Z)(rp S P)(rr S w)N E b c n x t l u m T g h)=
 contents X Z P w (st(replace_zero z)N)(st(replace_zero z)E)(st(replace_zero z)b)(st(replace_zero z)c)(st(replace_zero z)n)(st(replace_zero z)x)
 (st(replace_zero z)t)(st(replace_zero z)l)(st(replace_zero z)u)(st(replace_zero z)m)(st(replace_zero z)T)(st(replace_zero z)g)(st(replace_zero z)h).
Proof. unfold inst;rewrite contents_sub,sub_shift,instantiate_shift_term,ArithmeticOffsetSubstitutionSetup.parameters_inst;apply env;intro j;apply instantiate_shift_term. Qed.
Lemma matrix_ren X Z P w k s f:rename_formula f(matrix X Z P w k s)=matrix(ren f X)(rn f Z)(rp f P)(rr f w)(rn f k)(rr f s).
Proof. unfold matrix,label;cbn[rename_formula];rewrite ArithmeticFusedSelectedQueryTable.code_ren,contents_ren;reflexivity. Qed.
Lemma matrix_sub X Z P w k s f:subst_formula f(matrix X Z P w k s)=matrix(sub f X)(st f Z)(sp f P)(ss f w)(st f k)(ss f s).
Proof. unfold matrix,label,code,contents,ArithmeticFusedSelectedIndexedQuery.contents,rank;cbn[subst_formula];rewrite ArithmeticCallSyntax.invoke_subst,ArithmeticFusedSelectedIndexedQuery.occurrence_sub,ArithmeticFusedSelectedTypedMark.row_sub,ArithmeticTypedEnvironmentSyntax.typing_subst,ArithmeticHereditaryNormalSyntax.normal_subst,ArithmeticRankedRedexProgram.fact_subst;reflexivity. Qed.
Lemma matrix_ext X Z P w w' k s t (F:forall j,w j=w' j)(E:forall j,j<13->s j=t j):matrix X Z P w k s=matrix X Z P w' k t.
Proof. unfold matrix,contents,ArithmeticFusedSelectedIndexedQuery.contents,occ,ArithmeticFusedSelectedIndexedQuery.path,ArithmeticFusedSelectedIndexedPosition.position,ArithmeticFusedSelectedIndexedPosition.anchor,ArithmeticFusedSelectedContext.state,width,ArithmeticFusedSelectedQuerySource.box,ArithmeticOccurrenceCopyDescent.move,ArithmeticOccurrenceCopyDescent.subterm,ArithmeticOccurrenceCopyDescent.sublabel;repeat rewrite F;repeat rewrite E by lia;reflexivity. Qed.
Lemma matrix_bounded X Z P w k s:bounded(matrix X Z P w k s).
Proof. unfold matrix,contents,ArithmeticFusedSelectedIndexedQuery.contents,occ;repeat first[apply ArithmeticFusedSelectedIndexedPosition.position_bounded|apply ArithmeticCheckerFacts.fact_bounded|constructor]. Qed.
Definition schema:=ArithmeticFusedSelectedIndexedFinite.Schema 13 matrix matrix_ext matrix_ren matrix_sub matrix_bounded.
Definition book:=ArithmeticFusedSelectedIndexedFinite.book schema.
Definition fields (A V:term) (i:nat):=match i with 0=>A|_=>V end.
Definition active(e:fs)n t l:=ArithmeticCheckerFacts.fact(e 4)(Succ(e 5))Context[Zero;n;t;l;Zero;Zero].
Definition motive:=ArithmeticRankedOccurrenceInduction.Motive (fun e _ n t l _ _=>active e n t l)
 (fun e d n t l g h=>ArithmeticCheckerFacts.fact_bounded _ _ _ _)(fun e z d n t l g h eq=>ltac:(unfold active;rewrite(eq 4),(eq 5);reflexivity))
 (fun e d n t l g h f=>ltac:(unfold active;rewrite ArithmeticCheckerFacts.fact_rename;reflexivity))
 (fun e d n t l g h f=>ltac:(unfold active;rewrite ArithmeticCheckerFacts.fact_subst;reflexivity)).
Definition entry A V n t l:=active(ArithmeticFusedOccurrenceCopyInduction.pack 2(fun _=>Zero)(fields A V))n t l.
Definition put G X Z P w A N E b c n x t l u m T g h (B:derives G(book X Z P w A))(H:derives G(contents X Z P w N E b c n x t l u m T g h)):
 derives G(entry A(cap X w)n u m).
Proof.
 pose(s:=fun j=>nth j[N;E;b;c;n;x;t;l;u;m;T;g;h]Zero);pose(O:=and_left _ _ _ H).
 pose(small:=ArithmeticFusedSelectedIndexedLookup.inputs _ _ _ _ _ _ _ _ _ _ _ _ _ _ (and_right _ _ _ O)).
 pose(tt0:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ H)));pose(rr0:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ H)))).
 assert(bounds:forall j,j<13->derives G(Le(s j)(width X w))).
 { intros j hj;do 13(destruct j as [|j];[first[solve[let rec pick H:=first[exact H|exact(and_left _ _ _ H)|let r:=constr:(and_right _ _ _ H)in pick r] in pick small]|
 eapply transitive;[|apply ArithmeticFusedSelectedQueryCopy.includes_source];first[exact(fd _ _ _ _ _ _ 0 tt0)|exact(fd _ _ _ _ _ _ 1 tt0)|exact(fd _ _ _ _ _ _ 2 tt0)|exact(fd _ _ _ _ _ _ 3 tt0)|
 exact(ArithmeticRankStampNodes.used _ _ _ _ _ _ _ _ 4 rr0)|exact(ArithmeticRankStampNodes.used _ _ _ _ _ _ _ _ 5 rr0)]]|]);lia. }
 pose(tmp:=ArithmeticFusedSelectedQuery.store(fun _=>Zero)A(cap X w)).
 change(derives G(ArithmeticFusedSelectedQuery.cell tmp Zero n u m Zero Zero));eapply ArithmeticFusedSelectedQuery.install with(A:=ArithmeticFusedSelectedIndexedFinite.predicate schema X Z P w).
 - exact B.
 - unfold cap,code;cbn zeta;repeat first[exact(bounds 4 ltac:(lia))|exact(bounds 8 ltac:(lia))|exact(bounds 9 ltac:(lia))|apply zero|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone].
 - rewrite ArithmeticFusedSelectedIndexedFinite.pred_inst;eapply(ArithmeticFusedSelectedIndexedFinite.put schema G X Z P w(label n u m)s);[apply and_intro;[apply eq_reflexivity|exact H]|exact bounds].
Qed.
Definition physical G X Z P w N E b c n x t l u m T g h n0 u0 m0 (eqn:derives G(Eq n n0))(equ:derives G(Eq u u0))(eqm:derives G(Eq m m0))
 (H:derives G(contents X Z P w N E b c n x t l u m T g h)):derives G(contents X Z P w N E b c n0 x t l u0 m0 T g h).
Proof.
 pose proof(eq_subst G n n0 (contents(ren S X)(shift_term Z)(rp S P)(rr S w)(shift_term N)(shift_term E)(shift_term b)(shift_term c)(Var 0)(shift_term x)(shift_term t)(shift_term l)(shift_term u)(shift_term m)(shift_term T)(shift_term g)(shift_term h))eqn)as moven.
 pose proof(eq_subst G u u0 (contents(ren S X)(shift_term Z)(rp S P)(rr S w)(shift_term N)(shift_term E)(shift_term b)(shift_term c)(shift_term n0)(shift_term x)(shift_term t)(shift_term l)(Var 0)(shift_term m)(shift_term T)(shift_term g)(shift_term h))equ)as moveu.
 pose proof(eq_subst G m m0 (contents(ren S X)(shift_term Z)(rp S P)(rr S w)(shift_term N)(shift_term E)(shift_term b)(shift_term c)(shift_term n0)(shift_term x)(shift_term t)(shift_term l)(shift_term u0)(Var 0)(shift_term T)(shift_term g)(shift_term h))eqm)as movem.
 rewrite !inst_at,!instantiate_shift_term in moven,moveu,movem;exact (movem(moveu(moven(H)))). Qed.
Definition source G X Z P w N E b c n x t l u m T g h N0 t0 l0 g0 h0 (eqN:derives G(Eq N N0))(eqt:derives G(Eq t t0))(eql:derives G(Eq l l0))(eqg:derives G(Eq g g0))(eqh:derives G(Eq h h0))
 (H:derives G(contents X Z P w N E b c n x t l u m T g h)):derives G(contents X Z P w N0 E b c n x t0 l0 u m T g0 h0).
Proof.
 pose proof(eq_subst G N N0 (contents(ren S X)(shift_term Z)(rp S P)(rr S w)(Var 0)(shift_term E)(shift_term b)(shift_term c)(shift_term n)(shift_term x)(shift_term t)(shift_term l)(shift_term u)(shift_term m)(shift_term T)(shift_term g)(shift_term h))eqN)as moveN.
 pose proof(eq_subst G t t0 (contents(ren S X)(shift_term Z)(rp S P)(rr S w)(shift_term N0)(shift_term E)(shift_term b)(shift_term c)(shift_term n)(shift_term x)(Var 0)(shift_term l)(shift_term u)(shift_term m)(shift_term T)(shift_term g)(shift_term h))eqt)as movet.
 pose proof(eq_subst G l l0 (contents(ren S X)(shift_term Z)(rp S P)(rr S w)(shift_term N0)(shift_term E)(shift_term b)(shift_term c)(shift_term n)(shift_term x)(shift_term t0)(Var 0)(shift_term u)(shift_term m)(shift_term T)(shift_term g)(shift_term h))eql)as movel.
 pose proof(eq_subst G g g0 (contents(ren S X)(shift_term Z)(rp S P)(rr S w)(shift_term N0)(shift_term E)(shift_term b)(shift_term c)(shift_term n)(shift_term x)(shift_term t0)(shift_term l0)(shift_term u)(shift_term m)(shift_term T)(Var 0)(shift_term h))eqg)as moveg.
 pose proof(eq_subst G h h0 (contents(ren S X)(shift_term Z)(rp S P)(rr S w)(shift_term N0)(shift_term E)(shift_term b)(shift_term c)(shift_term n)(shift_term x)(shift_term t0)(shift_term l0)(shift_term u)(shift_term m)(shift_term T)(shift_term g0)(Var 0))eqh)as moveh.
 rewrite !inst_at,!instantiate_shift_term in moveN,movet,movel,moveg,moveh;exact (moveh(moveg(movel(movet(moveN(H)))))). Qed.
Theorem open_entry G X Z P w A n u m result (B:derives G(book X Z P w A))(H:derives G(entry A(cap X w)n u m))
 (go:forall K f s,movable G K f->derives K(contents(ren f X)(rn f Z)(rp f P)(rr f w)(s 0)(s 1)(s 2)(s 3)(rn f n)(s 5)(s 6)(s 7)(rn f u)(rn f m)(s 10)(s 11)(s 12))->derives K(rename_formula f result)):derives G result.
Proof.
 pose(tmp:=ArithmeticFusedSelectedQuery.store(fun _=>Zero)A(cap X w)).
 pose proof(ArithmeticFusedSelectedQuery.read G tmp (ArithmeticFusedSelectedIndexedFinite.predicate schema X Z P w) Zero n u m Zero Zero B H)as read;rewrite ArithmeticFusedSelectedIndexedFinite.pred_inst in read.
 eapply ArithmeticFusedSelectedIndexedFinite.open_value;[exact read|];intros K f s mv0 line0;change(derives K(matrix(ren f X)(rn f Z)(rp f P)(rr f w)(rn f(label n u m))s))in line0.
 pose proof(and_left _ _ _ line0)as eq;unfold label in eq;rewrite ArithmeticFusedSelectedQueryTable.code_ren in eq.
 pose(field:=fun j=>ArithmeticCallArguments.argument K Context Context [Zero;rn f n;rn f u;rn f m;Zero;Zero][Zero;s 4;s 8;s 9;Zero;Zero] j eq).
 eapply(go K f s mv0);eapply physical;[apply symmetry;exact(field 1)|apply symmetry;exact(field 2)|apply symmetry;exact(field 3)|eapply and_right;exact line0].
Qed.
End ArithmeticFusedSelectedIndexedActivation.
Print Assumptions ArithmeticFusedSelectedIndexedActivation.put.
