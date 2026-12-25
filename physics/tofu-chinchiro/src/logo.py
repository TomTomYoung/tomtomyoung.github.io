from fontTools.ttLib import TTFont
from fontTools.pens.svgPathPen import SVGPathPen
from fontTools.pens.transformPen import TransformPen
from math import sin,cos,radians
f=TTFont('/usr/share/fonts/opentype/noto/NotoSerifCJK-Bold.ttc',fontNumber=0)
g=f.getGlyphSet()
def text(st):
 s=''
 for i,c in enumerate(st):
  path=SVGPathPen(g)
  a=radians([-6,3,-5,5,-6,4][i]);m=[.112,.103,.107,.099,.109,.103][i];x=193+i*93;y=75+[2,-4,5,-4,3,-4][i]
  pen=TransformPen(path,(cos(a)*m,sin(a)*m,sin(a)*m-.012,-cos(a)*m,x-m*(500*cos(a)+370*sin(a))+.012*370,y+m*(370*cos(a)-500*sin(a))))
  g[f.getBestCmap()[ord(c)]].draw(pen)
  s+='<path d="'+path.getCommands()+'"/>'
 return s
def stamp():
 s=''
 for i,c in enumerate('豆腐'):
  path=SVGPathPen(g)
  g[f.getBestCmap()[ord(c)]].draw(TransformPen(path,(.066,0,0,-.056,22,57+i*54)))
  s+='<path d="'+path.getCommands()+'"/>'
 return s
print('''<svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" viewBox="0 0 748 158" stroke-linejoin="round">
<defs>
<linearGradient id="iv" x2="0" y2="1"><stop stop-color="#ffffff"/><stop offset="1" stop-color="#ffe4ae"/></linearGradient>
<g id="name">'''+text('チンチロリン')+'''</g></defs>
<g transform="translate(12,13) rotate(-8 55 65)">
<rect x="13" y="0" width="83" height="128" rx="10" fill="#901e15" stroke="#1b1514" stroke-width="7"/>
<rect x="10" y="0" width="83" height="124" rx="10" fill="#d73b20" stroke="#ffc37b" stroke-width="3"/>
<rect x="15" y="5" width="73" height="114" rx="6" fill="none" stroke="#ffdfaa" stroke-width="2"/>
<g fill="#fff6ce" stroke="#fff6ce" stroke-width="1.2" transform="translate(-3 1)">'''+stamp()+'''</g></g>
<g transform="rotate(-2 430 70) translate(-10,5)">
<use xlink:href="#name" fill="#080e1d" stroke="#080e1d" stroke-width="17" transform="translate(0 6)"/>
<use xlink:href="#name" fill="#f9ac48" stroke="#bb5a20" stroke-width="9" transform="translate(0 4)"/>
<use xlink:href="#name" fill="url(#iv)" stroke="#fff0c9" stroke-width="6"/>
<path d="M386 131Q537 92 718 110 Q588 107 394 142Z M447 145 Q536 122 631 125 Q528 130 447 145" fill="#ef6030"/>
<path fill="#ffcf66" d="M673 26L691 0 699 6 678 30ZM690 36L727 13 732 24 695 42ZM700 49L745 43 744 52 702 55Z"/>
</g></svg>''')
