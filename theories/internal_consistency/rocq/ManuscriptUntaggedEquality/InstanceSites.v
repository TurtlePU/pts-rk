(** Turn the projected codomain path and the two original classifier
    substitutions into an equality at independently chosen result sites. *)
From Stdlib Require Import List Lia.
From ManuscriptUntaggedEquality Require Import Family.
From ManuscriptUntaggedEquality Require InstanceModels StageAllocation StageModels ErasedCut
 Midpoint LogicalCases StageShare.
From ManuscriptSourceCoherence Require SubstituteState.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticRawSubstitutionModelSyntax ArithmeticModelCarrier.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation rn:=rename_term.
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation six V H W R:=(TypingProgram.model V R(Succ W)H).
Local Abbreviation cut W R w s x:=(fact R(Succ W)Substitute[Zero;w;s;x]).

Lemma target G W z (fits:derives G(Le W z)):
 derives G(Le(ArithmeticRawSubstitutionModelSyntax.target W)(it 2048 z)).
Proof.
 pose proof(ArithmeticTermTowerBounds.expression_bound(ArithmeticRawSubstitutionModelSyntax.target(Var 0))
  G(fun _=>W)z(fun _=>fits))as T;rewrite ArithmeticRawSubstitutionModelSyntax.target_subst in T.
 eapply transitive;[exact T|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
Qed.
Section Fixed.
Variables (G:list formula)(Q O Tag W R V H z P S K B D b n u v w s h a t j d x y:term)(N:nat->term).
Let e:=Midpoint.sites Q Tag W R V H.
Context (agree:ErasedCut.agrees)(orig:derives G(raw Q O))(sites:derives G(tables e))
 (source:derives G(raw B D))(old:derives G(six S K B D))(group:InstanceModels.group G z P N)
 (cover:derives G(Le(Midpoint.fee Q)W))(site_width:derives G(Le W z))
 (rw:derives G(Le B z))(sw:derives G(Le S z))
 (operand:derives G(fact O(Succ Q)Scope[n;u]))(lc:derives G(cut Q O u s x))(rc:derives G(cut Q O u t y))
 (arg:derives G(site e n u v w))(ls:derives G(site e(Succ n)s h a))(rs:derives G(site e(Succ n)t j d))
 (body:derives G(answer S K b(Succ n)a d)).
Theorem outputs xl xr yl yr (left:derives G(site e n x xl xr))(right:derives G(site e n y yl yr)):
 derives G(answer(it 3744 z)(N 3)(it 3744 z)n xr yr).
Proof.
 pose(recv:=StageModels.raw_model _ _ _ _ _ _ group).
 pose(small:=snd(StageModels.members _ _ _ _ _ _ group 0 ltac:(lia))).
 pose(grow:=ArithmeticTermTowerBounds.increasing 2048 G z).
 pose(wide:=transitive _ _ _ _ site_width grow).
 pose(base:=and_left _ _ _ (and_right _ _ _ sites)).
 pose(copy:=fun xs=>ArithmeticModelCarrier.original_fact G _ _ _ _ Scope xs wide base recv).
 pose(sc:=LogicalCases.syntax _ _ _ _ _ _ arg).
 eapply(InstanceModels.instantiate G z P N n w a d xr yr z group).
 - exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 0 sc)site_width).
 - exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 1 sc)site_width).
 - exact(copy _ sc).
 - exact(copy _ (LogicalCases.syntax _ _ _ _ _ _ ls)).
 - exact(copy _ (LogicalCases.syntax _ _ _ _ _ _ rs)).
 - exact(ErasedCut.selected agree G Q O Tag W R V H _ P n u s x v w h a xl xr
   orig sites recv cover(target _ _ _ site_width)operand lc arg ls left).
 - exact(ErasedCut.selected agree G Q O Tag W R V H _ P n u t y v w j d yl yr
   orig sites recv cover(target _ _ _ site_width)operand rc arg rs right).
 - exact(StageShare.rebase _ _ _ _ _ _ _ _ _ _ _ _ _ source recv old small
   (transitive _ _ _ _ rw grow)sw body).
Qed.
End Fixed.
Print Assumptions outputs.

Local Ltac normalize_site H :=
 unfold Sites.site, Sites.tables, act, Midpoint.sites in H; cbn[nth] in H;
 rewrite ?SubstituteState.width_ren in H.

Theorem result_family G Q O Tag W R V H z P S K B D b n u v w s h a t j d x y N
 (e:=Midpoint.sites Q Tag W R V H)
 (agree:ErasedCut.agrees)(orig:derives G(raw Q O))(sites:derives G(tables e))
 (source:derives G(raw B D))(old:derives G(six S K B D))(group:InstanceModels.group G z P N)
 (cover:derives G(Le(Midpoint.fee Q)W))(site_width:derives G(Le W z))
 (rw:derives G(Le B z))(sw:derives G(Le S z))
 (operand:derives G(fact O(Succ Q)Scope[n;u]))(lc:derives G(cut Q O u s x))(rc:derives G(cut Q O u t y))
 (arg:derives G(site e n u v w))(ls:derives G(site e(Succ n)s h a))(rs:derives G(site e(Succ n)t j d))
 (body:derives G(answer S K b(Succ n)a d)):
 derives G(family e(it 3744 z)(N 3)(it 3744 z)n x y).
Proof.
 apply Family.introduce;intros J f xl xr yl yr m L U.
 pose proof(m _ orig)as orig';pose proof(m _ source)as source';rewrite model_rename in orig',source'.
 pose proof(m _ old)as old';rewrite TypingViews.model_ren in old'.
 pose proof(m _ sites)as sites';rewrite tables_ren in sites'.
 pose proof(m _ cover)as cover';cbn[rename_formula]in cover';rewrite Midpoint.fee_ren in cover'.
 pose proof(m _ operand)as sc;pose proof(m _ lc)as left;pose proof(m _ rc)as right;rewrite fact_rename in sc,left,right.
 pose proof(m _ arg)as arg';pose proof(m _ ls)as ls';pose proof(m _ rs)as rs';rewrite site_ren in arg',ls',rs'.
 unfold e in L,U,sites',arg',ls',rs'. normalize_site L;normalize_site U;normalize_site sites';
  normalize_site arg';normalize_site ls';normalize_site rs'.
 pose(g:=StageAllocation.normalize J z f 2048 (rn f P) 4 InstanceModels.levels _
  (StageModels.move_group _ _ _ _ _ _ _ _ m group)).
 pose proof(m _ body)as body';rewrite answer_ren in body'.
 rewrite !ArithmeticTermTowerBounds.iterate_rename.
 exact(outputs J (rn f Q)(rn f O)(rn f Tag)(rn f W)(rn f R)(rn f V)(rn f H)(rn f z)(rn f P)
  (rn f S)(rn f K)(rn f B)(rn f D)(rn f b)(rn f n)(rn f u)(rn f v)(rn f w)
  (rn f s)(rn f h)(rn f a)(rn f t)(rn f j)(rn f d)(rn f x)(rn f y) _
  agree orig' sites' source' old' g cover'(m _ site_width)(m _ rw)(m _ sw)
  sc left right arg' ls' rs' body' xl xr yl yr L U).
Qed.
Print Assumptions result_family.
