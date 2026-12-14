(** Inspect the physical offset of the entire redex. Only its hidden
    dependent family is synthesized, at the incremented cutoff. *)
From Stdlib Require Import List Lia.
From ManuscriptCutOffset Require Bank Allocate Actions Guard Hidden Sorts.
From ManuscriptCutScope Require Board Tip.
From ManuscriptFormationGraph Require CutFrames CutSpine RuleGraph CutAppView CutAppGuards CutAppHidden.
From ManuscriptFundedBeta Require Sources Site Redex Use.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftProgram ArithmeticCallArguments ArithmeticSuccessorDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation row e op xs:=(fact(e 6)(Succ(e 5))op xs).
Local Abbreviation off:= (CutSpine.act_term false).
Definition data G(e w a v:env) dm:=(
 derives G(RuleGraph.guard(e 1)(e 2)RuleGraph.beta a)*
 derives G(model(e 1)(e 2)(Succ(e 1)))*
 derives G(ArithmeticOffsetSubstitutionSetup.conditions(Actions.small e v))*
 derives G(Actions.physical e)*le G(Bank.images(e 1))(e 19)*le G(e 19)(e 7)*
 le G(w 5)(a 2)*le G(w 4)(e 1)*
 derives G(row e Natural[w 2;Add(a 2)(w 4)])*derives G(row e Context[Add(a 2)(w 4);w 3])*
 derives G(row e Natural[dm;Succ(Add(a 2)(w 4))])*
 derives G(off e(w 5)(w 4)(Sources.redex a)(w 16))*
 derives G(off e(w 5)(w 4)(a 12)(w 17))*derives G(off e(w 5)(w 4)(a 13)(w 18)))%type.
Lemma move G J f e w a v dm (mv0:mv G J f)(h:data G e w a v dm):
 data J(act f e)(act f w)(act f a)(act f v)(rn f dm).
Proof.
 destruct h as [[[[[[[[[[[[[gd raw] bank] table] room] small] cut] cap] num] ctx] sn] redex] classifier] contractum].
 pose proof(mv0 _ gd)as g;rewrite (Tip.guard_ren true) in g.
 pose proof(mv0 _ raw)as r;rewrite model_rename in r.
 pose proof(mv0 _ bank)as b;rewrite ArithmeticOffsetSubstitutionSetup.conditions_rename,Hidden.bank_ren in b.
 pose proof(mv0 _ table)as o;rewrite Hidden.physical_ren in o.
 pose proof(mv0 _ room)as wide;cbn [rename_formula] in wide;rewrite Allocate.images_ren in wide.
 pose proof(mv0 _ num)as n;rewrite fact_rename in n.
 pose proof(mv0 _ ctx)as c;rewrite fact_rename in c.
 pose proof(mv0 _ sn)as next;rewrite fact_rename in next.
 pose proof(mv0 _ redex)as red;rewrite Redex.image_ren,Sources.redex_ren in red.
 pose proof(mv0 _ classifier)as ty;rewrite Redex.image_ren in ty.
 pose proof(mv0 _ contractum)as body;rewrite Redex.image_ren in body.
 exact (((((((((((((g,r),b),o),wide),mv0 _ small),mv0 _ cut),mv0 _ cap),n),c),next),red),ty),body).
Qed.
Lemma after_family G(e w a v:env) dm B Z (h:data G e w a v dm)
 (family:derives G(off e(Succ(w 5))(w 4)(a 5)B))
 (use:Site.use G false e w a(Add(a 2)(w 4))dm Z):derives G Z.
Proof.
 pose(orig:=h);unfold data in h;destruct h as [[[[[[[[[[[[[gd raw] bank] table] room] small] cut] cap] num] ctx] sn] redex] classifier] contractum].
 eapply(Redex.read _ false e(w 5)(w 4)(a 4)(a 6)(a 7)(w 16)Z table redex).
 intros J f A s u l mv0 shape lift dom body arg.
 destruct(move _ _ _ _ _ _ _ _ mv0 orig)as [[[[[[[[[[[[[g r] bank'] tab] room'] size] k] amt] nrow] context_row] succ] _] left] right].
 pose proof(mv0 _ family)as fam;rewrite Redex.image_ren in fam.
 pose(subj:=ArithmeticCallArguments.four_equal _ _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)
  (ArithmeticEquality.symmetry _ _ _ lift)(eq_reflexivity _ _)(eq_reflexivity _ _)body).
 pose(aa:=act f a);pose(ww:=act f w);pose(ee:=act f e);pose(vv:=act f v).
 pose(nfit:=Workspace.field _ _ _ _ _ 1(Board.original_number J true aa _ _ g)).
 pose(kb:=transitive _ _ _ _ k nfit).
 destruct(Site.grades J _ _ aa g)as [[i j] _].
 apply(use J f A(rn f B)s u(rn f(w 4))mv0);constructor;try assumption;try apply eq_reflexivity.
 - exact(Guard.weak J true ee aa vv(ww 5)(ww 4)(ww 2)(ww 3)(rn f dm)A(rn f B)s u(ww 17)(ww 18) g r bank' tab k amt dom fam subj arg left right nrow context_row succ).
 - exact(Sorts.action J ee vv _ _ _ _ r bank' tab room'(successor_right _ _ _ kb)amt i).
 - exact(Sorts.action J ee vv _ _ _ _ r bank' tab room'(ArithmeticSuccessorDeductions.successor_monotone _ _ _ kb)amt j).
 - pose(price:=fun k0 d x y(h:derives J(off ee k0 d x y))=>transitive _ _ _ _ (Workspace.field _ _ _ _ _ 3 h)size).
   intros [|[|[|[|[|[|[|t]]]]]]] lim;cbn[nth];try lia;first[exact(price _ _ _ _ dom)|exact(price _ _ _ _ fam)|exact(price _ _ _ _ subj)|
    exact(price _ _ _ _ arg)|exact(price _ _ _ _ left)|exact(price _ _ _ _ right)|exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 dom)size)].
Qed.
Theorem select G(e w a v:env) dm Z(h:data G e w a v dm)(use:Site.use G false e w a(Add(a 2)(w 4))dm Z):derives G Z.
Proof.
 pose(orig:=h);unfold data in h;destruct h as [[[[[[[[[[[[[gd raw] bank] table] room] small] cut] cap] num] ctx] sn] redex] classifier] contractum].
 eapply(Hidden.old G e v(Succ(a 2))(Succ(w 5))(w 4)(a 5)Z raw bank table room cap(ArithmeticSuccessorDeductions.successor_monotone _ _ _ cut)
 (snd(CutAppHidden.scopes _ true _ _ _ gd))).
 intros J f mv0 B _ _ fam;exact(after_family _ _ _ _ _ _ B _ (move _ _ _ _ _ _ _ _ mv0 orig)fam(Use.compose _ _ _ _ _ _ _ _ _ _ mv0 use)).
Qed.
Print Assumptions select.
